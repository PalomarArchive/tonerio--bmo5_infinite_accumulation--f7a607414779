module

public import BMO5.Clock
public import BMO5.Inverse

@[expose] public section

set_option genInjectivity false

namespace BMO.Tape
open Grid Q

def blank (p : Q) : C := ⟨p,[],[]⟩

theorem startB : Pass 6 (blank b) (Mark 1) := ⟨rfl,rfl⟩
theorem startD : Pass 11 (blank d) (Mark 2) := ⟨rfl,rfl⟩
theorem startA : Pass 21 (blank a) (Mark 3) := ⟨rfl,rfl⟩

def ink : W → Nat
  | [] => 0
  | false::t => ink t
  | true::t => ink t + 1

theorem inkO (w : W) : ink (O w)=ink w := by cases w <;> rfl
theorem inkV (k : Nat) : ink (V k [])=k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
theorem inkU (k : Nat) : ink (U k [])=k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem readMark {x y : Nat} (h : Mark x=Mark y) : x=y := by
  have eq := congrArg (fun s => ink s.r) h
  change ink (O (U (2*x) []))+1=ink (O (U (2*y) []))+1 at eq
  rw [inkO,inkO,inkU,inkU] at eq
  have c := cancel eq
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq c) (by decide))
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq c.symm) (by decide))

theorem readFinal {i j : Nat} (h : Fin (K i)=Fin (K j)) : H i=H j := by
  have eq := congrArg (fun s => ink s.l) h
  change ink (V (K i) [])+1=ink (V (K j) [])+1 at eq
  rw [inkV,inkV] at eq
  have same : A i=A j := by nb [(identityK i).symm,eq,identityK j]
  have order {u v : Nat} (e : A u=A v) : u ≤ v := by
    cases Nat.lt_or_ge v u with
    | inr l => exact l
    | inl l =>
      have p : A (v+1) ≤ A u := monoA l
      rw [twice] at p
      exact False.elim (Nat.not_succ_le_zero 0 (by nb [p,e,floorA v]))
  exact congrArg H (Nat.le_antisymm (order same) (order same.symm))

theorem noMix {x k : Nat} (e : Mark x=Fin k) : False := by
  have h : false=true := congrArg halt e
  cases h

theorem positive {x y : Nat} (h : 0<x) (p : Reach x y) : 0<y := by
  obtain ⟨_,r⟩ := p
  cases r with
  | root => exact h
  | more _ e => nb [small e]

theorem extend {x y z : Nat} (p : Reach x y) (e : Edge y z) : Reach x z := by
  obtain ⟨_,p⟩ := p
  exact ⟨_,.more p e⟩

/-- Every microstate is assigned its *first* future observation, including
    the current one. A final tape remembers its fatal index. -/
def Allowed (x : Nat) (t : C) :=
  (∃ y, Reach x y ∧ t=Mark y) ∨ (∃ j, Reach x (H j) ∧ t=Fin (K j))
def Scan (x : Nat) (s : C) := ∃ n t, Pass n s t ∧ flag t=true ∧ Allowed x t

theorem seen {x : Nat} {s : C} (p : Scan x s) (e : flag s=true) : Allowed x s := by
  obtain ⟨n,t,h,b,u⟩ := p
  rw [first (refl s) h e b]
  exact u

theorem follow {x : Nat} {s : C} (small : 0<x) (p : Scan x s) : Scan x (step s) := by
  obtain ⟨n,t,h,b,u⟩ := p
  cases n with
  | succ n => exact ⟨n,t,(uncons h).2,b,u⟩
  | zero =>
    have eq : s=t := h.1
    subst t
    cases u with
    | inr f =>
      obtain ⟨j,r,rfl⟩ := f
      exact ⟨0,Fin (K j),refl _,rfl,.inr ⟨j,r,rfl⟩⟩
    | inl a =>
      obtain ⟨y,r,rfl⟩ := a
      cases next y with
      | halt j e =>
        subst y
        exact ⟨_,_,fatal j,rfl,.inr ⟨j,r,rfl⟩⟩
      | move z e =>
        have q := extend r e
        obtain ⟨_,_,e⟩ := e
        exact ⟨_,_,jump e,marked (positive small q),.inl ⟨z,q,rfl⟩⟩

theorem scanAll {x n : Nat} {s : C} (small : 0<x) (p : Pass n s (Mark x)) (i : Nat) :
    Scan x (walk i s) := by
  have go (m : Nat) (a : C) (h : Scan x a) : Scan x (walk m a) := by
    induction m generalizing a with
    | zero => exact h
    | succ m ih => exact ih _ (follow small h)
  exact go i s ⟨n,_,p,marked small,.inl ⟨x,⟨0,.root _⟩,rfl⟩⟩

theorem overlap {x y : Nat} {s : C} (p : Scan x s) (q : Scan y s) :
    ∃ z, Reach x z ∧ Reach y z := by
  obtain ⟨_,u,f,h,a⟩ := p
  obtain ⟨_,v,g,k,b⟩ := q
  have eq := first f g h k
  subst v
  cases a with
  | inl l =>
    obtain ⟨i,r,rfl⟩ := l
    cases b with
    | inl t =>
      obtain ⟨j,t,e⟩ := t
      rw [← readMark e] at t
      exact ⟨i,r,t⟩
    | inr t => obtain ⟨_,_,e⟩ := t;exact False.elim (noMix e)
  | inr l =>
    obtain ⟨i,r,rfl⟩ := l
    cases b with
    | inl t => obtain ⟨_,_,e⟩ := t;exact False.elim (noMix e.symm)
    | inr t =>
      obtain ⟨j,t,e⟩ := t
      rw [← readFinal e] at t
      exact ⟨H i,r,t⟩

theorem separate {i j x y : Nat} {s t : C} (p : Pass i s (Mark x)) (q : Pass j t (Mark y))
    (px : 0<x) (py : 0<y) (lx : x<5) (ly : y<5) (d : x≠y) (m n : Nat) :
    walk m s ≠ walk n t := by
  intro eq
  have a := scanAll px p m
  rw [eq] at a
  obtain ⟨_,⟨_,r⟩,⟨_,u⟩⟩ := overlap a (scanAll py q n)
  exact d (rootUnique lx ly r u).1

/-- Stronger than comparison of the return coordinates. Includes all
    intermediate configurations and the absorbing F0 tapes, up to shift. -/
theorem noCommonTape (m n : Nat) :
    walk m (blank b) ≠ walk n (blank d) ∧
    walk m (blank b) ≠ walk n (blank a) ∧
    walk m (blank d) ≠ walk n (blank a) :=
  ⟨separate startB startD (by decide) (by decide) (by decide) (by decide) (by decide) m n,
   separate startB startA (by decide) (by decide) (by decide) (by decide) (by decide) m n,
   separate startD startA (by decide) (by decide) (by decide) (by decide) (by decide) m n⟩

theorem walkAdd (p n : Nat) (s : C) : walk (p+n) s = walk n (walk p s) := by
  induction p generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ p ih => rw [Nat.succ_add];exact ih (step s)

theorem checkpoint {i n x y : Nat} {s : C} (p : Pass n s (Mark x)) (r : Run i x y) :
    ∃ u, walk u s=Mark y := by
  induction r with
  | root => exact ⟨n,p.1⟩
  | more _ e ih =>
    obtain ⟨u,h⟩ := ih p
    obtain ⟨k,r,e⟩ := e
    refine ⟨u+(clockSum k+price (K k) (r+1)+1),?_⟩
    rw [walkAdd,h]
    exact (jump e).1

theorem haltFlag {s : C} (e : halt s=true) : flag s=true ∧ step s=s := by
  cases s with
  | mk q l r =>
    cases q <;> first | cases e | skip
    change (!read r)=true at e
    cases h : read r with
    | true => rw [h] at e; cases e
    | false =>
      refine ⟨e,?_⟩
      change (if read r then right Q.e false l r else C.mk f l r)=_
      rw [h]; rfl

theorem frozen {s : C} (h : halt s=true) (n : Nat) : walk n s=s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,(haltFlag h).2,ih]

theorem earliest {i n : Nat} {s t : C} (p : Pass i s t) (h : flag (walk n s)=true) : i ≤ n := by
  induction i generalizing n s with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    cases n with
    | zero => cases h.symm.trans (uncons p).1
    | succ n => exact Nat.succ_le_succ (ih (uncons p).2 h)

theorem clockLower (j : Nat) : (2^j)*(2^j) ≤ clockSum j+1 := by
  cases j with
  | zero => exact Nat.le_refl _
  | succ j =>
    have one : 1 ≤ 2^j := by nb [(show j+1 ≤ 2^j from Nat.lt_two_pow_self)]
    have p := identityK j
    unfold A at p
    have h : 2^j ≤ K j := by nb [mulL 4 one,p.symm]
    rw [Nat.pow_succ,clockSum]
    unfold toll
    nb [mulL 4 (Nat.mul_le_mul h h)]

/-- A reported halt determines a reached fatal index and its unavoidable
    clock cost. No appeal to external reductions or axioms. -/
theorem haltBound {n x i : Nat} {s : C} (b : 0<x) (p : Pass i s (Mark x))
    (h : halt (walk n s)=true) :
    ∃ j, Reach x (H j) ∧ (2^j)*(2^j) ≤ n := by
  have y := seen (scanAll b p n) (haltFlag h).1
  cases y with
  | inl a =>
    obtain ⟨_,_,e⟩ := a
    rw [e] at h
    cases h
  | inr a =>
    obtain ⟨j,⟨l,r⟩,_⟩ := a
    refine ⟨j,⟨l,r⟩,?_⟩
    obtain ⟨z,d⟩ := checkpoint p r
    cases Nat.lt_or_ge z n with
    | inr u =>
      obtain ⟨w,e⟩ := Nat.le.dest u
      rw [← e,walkAdd,frozen h] at d
      rw [d] at h
      cases h
    | inl u =>
      obtain ⟨w,e⟩ := Nat.le.dest u
      change z+1+w=n at e
      have a := (haltFlag h).1
      rw [← e, Nat.add_assoc,walkAdd,d, Nat.add_comm 1 w] at a
      have cost := earliest (n:=w) (fatal j) a
      nb [clockLower j,cost,e]

theorem halting {x i : Nat} {s : C} (b : 0<x) (p : Pass i s (Mark x)) :
    (∃ n, halt (walk n s)=true) ↔ ∃ j, Reach x (H j) := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨j,r,_⟩ := haltBound b p h
    exact ⟨j,r⟩
  · rintro ⟨j,_,r⟩
    obtain ⟨z,d⟩ := checkpoint p r
    refine ⟨z+(clockSum j+2*K j+1+1),?_⟩
    rw [walkAdd,d,walk,(fatal j).1];rfl
end BMO.Tape
