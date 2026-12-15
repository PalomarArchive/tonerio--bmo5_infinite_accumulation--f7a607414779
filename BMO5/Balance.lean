module

public import BMO5.Arith
public meta import Lean.Elab.Tactic.ElabTerm
import Lean

meta section

set_option genInjectivity false

/- Elaboration only. `nb [h₁, …]` adds natural inequalities/equalities,
   cancels common terms, and checks any remaining slack coefficientwise.
   Every resulting term is a composition of Arith lemmas, not a call to
   this metaprogram. No arithmetic decision procedure is trusted. -/
namespace Grid.Build
open Lean Meta Elab Tactic

private abbrev M := List Expr
private abbrev P := List (M × Nat)
private def n := mkRawNatLit
private def pl := mkApp2 (mkConst ``Nat.add)
private def ti := mkApp2 (mkConst ``Nat.mul)
private def mon (m : M) := m.foldr ti (n 1)
private def co (v : M × Nat) := ti (mon v.1) (n v.2)
private def pol (p : P) := p.foldr (fun v r => pl (co v) r) (n 0)
private def app (name : Name) (xs : Array Expr) := mkAppN (mkConst name) xs
private def refl (x : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) x
private def lex : M → M → Bool
  | [], xs => !xs.isEmpty
  | _, [] => false
  | a::p, b::q => if a == b then lex p q else Expr.lt a b

-- Multiplication by a fixed monomial preserves graded lexicographic order.
private def mlt (a b : M) := if a.length == b.length then lex a b else decide (a.length < b.length)

private def mm (a b : M) : M × Expr :=
  match a,b with
  | [],_ => (b, app ``Nat.one_mul #[mon b])
  | _,[] => (a, app ``Nat.mul_one #[mon a])
  | x::s,y::t =>
    if Expr.lt y x then
      let (r,h) := mm (x::s) t
      (y::r,app ``prodR #[mon a,y,mon t,mon r,h])
    else
      let (r,h) := mm s (y::t)
      (x::r,app ``prodL #[x,mon s,mon b,mon r,h])
termination_by a.length + b.length

private def plus (a b : P) : P × Expr :=
  match a,b with
  | [],_ => (b,app ``Nat.zero_add #[pol b])
  | _,[] => (a,refl (pol a))
  | (x,i)::s,(y,j)::t =>
    if x == y then
      let (r,h) := plus s t
      ((x,i+j)::r,app ``sumEq #[mon x,n i,pol s,n j,pol t,pol r,h])
    else if mlt x y then
      let (r,h) := plus s ((y,j)::t)
      ((x,i)::r,app ``sumL #[co (x,i),pol s,pol b,pol r,h])
    else
      let (r,h) := plus ((x,i)::s) t
      ((y,j)::r,app ``sumR #[pol a,co (y,j),pol t,pol r,h])
termination_by a.length + b.length

private def times (a : M × Nat) (b : P) : P × Expr :=
  match b with
  | [] => ([],refl (n 0))
  | (y,j)::t =>
    let (w,h) := mm a.1 y
    let z := (w,a.2*j)
    let p := app ``coeff #[mon a.1,n a.2,mon y,n j,mon w,h]
    let (r,k) := times a t
    (z::r,app ``row #[co a,co (y,j),pol t,co z,pol r,p,k])

private def mul (a b : P) : P × Expr :=
  match a with
  | [] => ([],app ``Nat.zero_mul #[pol b])
  | x::s =>
    let (u,h) := times x b
    let (v,k) := mul s b
    let (r,l) := plus u v
    (r,app ``mat #[co x,pol s,pol b,pol u,pol v,pol r,h,k,l])

private def parse (fuel : Nat) (e : Expr) : MetaM (P × Expr) := do
  let fuel+1 := fuel | throwError "nb: nesting limit"
  let x := e.consumeMData
  if let some i ← getNatValue? x then
    if i == 0 then return ([],refl (n 0))
    return ([( [],i)],app ``num #[n i])
  let c := x.getAppFn.constName?.getD .anonymous
  let add := [``HAdd.hAdd,``Add.add,``Nat.add,``Nat.succ].contains c
  if add || [``HMul.hMul,``Mul.mul,``Nat.mul].contains c then
    let a := if c == ``Nat.succ then x.appArg! else x.appFn!.appArg!
    let b := if c == ``Nat.succ then n 1 else x.appArg!
    let (u,h) ← parse fuel a
    let (v,k) ← parse fuel b
    let (r,l) := if add then plus u v else mul u v
    let g := if add then pl else ti
    let p := app (if add then ``joinEq else ``joinMul) #[a,pol u,b,pol v,h,k]
    return (r,app ``relay #[x,g (pol u) (pol v),pol r,p,l])
  return ([([x],1)],app ``atom #[x])

private def subp (a b : P) : MetaM Expr := do
  match a,b with
  | [],_ => return app ``Nat.zero_le #[pol b]
  | (x,i)::s,(y,j)::t =>
    if x == y && i ≤ j then
      let h := app ``Nat.le_add_right #[n i, n (j-i)]
      return app ``keep #[mon x,n i,pol s,n j,pol t,h,← subp s t]
    if mlt y x then return app ``skip #[pol a,co (y,j),pol t,← subp a t]
    throwError "nb: unbalanced {pol a} ≤ {pol b}"
  | _,_ => throwError "nb: unbalanced {pol a} ≤ 0"

private def sides (x : Expr) : MetaM (Bool × Expr × Expr) := do
  let x := x.consumeMData
  let c := x.getAppFn.constName?.getD .anonymous
  let lt := [``LT.lt,``Nat.lt].contains c
  unless lt || [``Eq,``LE.le,``Nat.le].contains c do throwError "nb: expected Nat relation, got {x}"
  let a := x.appFn!.appArg!
  return (c == ``Eq, if lt then pl a (n 1) else a, x.appArg!)

elab "nb" "[" hs:term,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let (eq,a,b) ← sides (← instantiateMVars (← g.getType))
  let mut c := n 0
  let mut d := n 0
  let mut h := if eq then refl c else app ``Nat.le_refl #[c]
  for stx in hs.getElems do
    let p ← instantiateMVars (← elabTerm stx none)
    let (e,u,v) ← sides (← instantiateMVars (← inferType p))
    if eq && !e then throwError "nb: inequality in equality"
    let p := if e && !eq then app ``Nat.le_of_eq #[u,v,p] else p
    h := if eq then app ``joinEq #[c,d,u,v,h,p] else app ``Nat.add_le_add #[c,d,u,v,h,p]
    c := pl c u
    d := pl d v
  let x := pl a d
  let y := pl b c
  let (u,p) ← parse 128 x
  let (v,q) ← parse 128 y
  let k ← if eq then do
      if u != v then throwError "nb: unbalanced {pol u} = {pol v}"
      pure (app ``doneEq #[x,y,pol u,p,q])
    else do pure (app ``doneLe #[x,y,pol u,pol v,p,q,← subp u v])
  g.assign (app (if eq then ``uncrossEq else ``uncross) #[a,b,c,d,h,k])
  replaceMainGoal []

end Grid.Build
