module

public import BMO5.Forest

@[expose] public section

set_option genInjectivity false

/- The common machine in the 167198 naming. Tape halves are closest first,
   the head is the first symbol of the right half. Only the rightmost zeros
   are implicit. The absorbing configuration is F reading zero (we do not
   erase the rest of its tape). The clock stops just before the undefined
   transition. -/
namespace BMO.Tape
open Grid
inductive Q where | a | b | c | d | e | f
open Q
abbrev W := List Bool
structure C where
  q : Q
  l : W
  r : W

def I (w : W) : W := true :: w
def O : W → W | [] => [] | u :: w => false :: u :: w
def read : W → Bool | [] => false | u :: _ => u
def pop : W → W | [] => [] | _ :: w => w
def empty : W → Bool | [] => true | _ :: _ => false
def put (b : Bool) (w : W) := if b then I w else O w

def left (p : Q) (v : Bool) (l r : W) : C := ⟨p,pop l,put (read l) (put v (pop r))⟩
def right (p : Q) (v : Bool) (l r : W) : C := ⟨p,put v l,pop r⟩

/-- 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE -/
def step (s : C) : C :=
  let l := s.l
  let r := s.r
  match s.q with
  | a => if read r then left c true l r else right b true l r
  | b => if read r then left d false l r else right c true l r
  | c => if read r then right b false l r else left a true l r
  | d => if read r then left e true l r else left b true l r
  | e => if read r then left a false l r else right f true l r
  | f => if read r then right e false l r else s

def halt (s : C) : Bool := match s.q with
  | a => false | b => false | c => false | d => false | e => false | f => !(read s.r)

/-- Observable return: D on a first 1011, nothing on the left. Also stop
   at F0. No pass below is allowed to skip either kind of observation. -/
def flag (s : C) : Bool := match s.q with
  | a => false | b => false | c => false | e => false | f => !(read s.r)
  | d => read s.r && empty s.l && !read (pop s.r) && read (pop (pop s.r)) && read (pop (pop (pop s.r)))

def walk : Nat → C → C | 0,s => s | n+1,s => walk n (step s)
def quiet : Nat → C → Bool | 0,_ => true | n+1,s => !(flag s) && quiet n (step s)

def Pass (n : Nat) (s t : C) : Prop := walk n s=t ∧ quiet n s=true

theorem refl (s : C) : Pass 0 s s := ⟨rfl,rfl⟩

theorem cons {s t : C} {n : Nat} (h : flag s=false) (p : Pass n (step s) t) : Pass (n+1) s t := by
  refine ⟨p.1,?_⟩
  rw [quiet,h,p.2];rfl

theorem uncons {s t : C} {n : Nat} (p : Pass (n+1) s t) : flag s=false ∧ Pass n (step s) t := by
  obtain ⟨r,l⟩ := p
  rw [quiet] at l
  cases g : flag s with
  | false => rw [g] at l;exact ⟨rfl,r,l⟩
  | true => rw [g] at l;cases l

theorem cat {n m : Nat} {s u t : C} (p : Pass n s u) (q : Pass m u t) : Pass (n+m) s t := by
  induction n generalizing s with
  | zero =>
    have e : s=u := p.1
    rw [Nat.zero_add,e];exact q
  | succ n ih =>
    obtain ⟨f,r⟩ := uncons p
    rw [Nat.succ_add]
    exact cons f (ih r)

theorem clock {n m : Nat} {s t : C} (e : n=m) (p : Pass n s t) : Pass m s t := e ▸ p

theorem first {n m : Nat} {s u t : C} (p : Pass n s u) (q : Pass m s t)
    (fu : flag u=true) (ft : flag t=true) : u=t := by
  induction n generalizing m s with
  | zero =>
    have e : s=u := p.1
    subst u
    cases m with
    | zero => exact q.1
    | succ m => cases fu.symm.trans (uncons q).1
  | succ n ih =>
    cases m with
    | zero =>
      have e : s=t := q.1
      subst t
      cases ft.symm.trans (uncons p).1
    | succ m => exact ih (uncons p).2 (uncons q).2

/- Right, reversed and unary blocks. -/
def T : Nat → W → W | 0,r => r | k+1,r => I (O (T k r))
def V : Nat → W → W | 0,l => l | k+1,l => O (I (V k l))
def U : Nat → W → W | 0,w => w | k+1,w => I (U k w)

theorem rot0 (n : Nat) (w : W) : O (T n w)=V n (O w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [T,V,ih]
theorem rot1 (n : Nat) (w : W) : I (V n w)=T n (I w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [V,T,ih]

theorem endT (n : Nat) (w : W) : T n (I (O w))=T (n+1) w := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => I (O t)) ih

theorem endV (n : Nat) (w : W) : V n (O (I w))=V (n+1) w := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => O (I t)) ih

theorem endU (n : Nat) (w : W) : U n (I w)=U (n+1) w := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg I ih

/- Throughout, a two-step local identity is checked by definitional
   reduction. The block inductions include the no-skipped-observation bit. -/
theorem eastB (n : Nat) (l r : W) : Pass (2*n) ⟨b,l,V n r⟩ ⟨b,V n l,r⟩ := by
  induction n generalizing l with
  | zero => exact refl _
  | succ n ih =>
    have p : Pass 2 ⟨b,l,V (n+1) r⟩ ⟨b,O (I l),V n r⟩ := ⟨rfl,rfl⟩
    have h := cat p (ih (O (I l)))
    rw [endV] at h
    exact clock (by nb []) h

theorem eastE (n : Nat) (l r : W) : Pass (2*n) ⟨e,l,V n r⟩ ⟨e,V n l,r⟩ := by
  induction n generalizing l with
  | zero => exact refl _
  | succ n ih =>
    have p : Pass 2 ⟨e,l,V (n+1) r⟩ ⟨e,O (I l),V n r⟩ := ⟨rfl,rfl⟩
    have h := cat p (ih (O (I l)))
    rw [endV] at h
    exact clock (by nb []) h

theorem eastC (n : Nat) (l r : W) : Pass (2*n) ⟨c,l,T n r⟩ ⟨c,T n l,r⟩ := by
  induction n generalizing l with
  | zero => exact refl _
  | succ n ih =>
    have p : Pass 2 ⟨c,l,T (n+1) r⟩ ⟨c,I (O l),T n r⟩ := by
      change Pass 2 ⟨c,l,I (O (T n r))⟩ _
      cases T n r <;> exact ⟨rfl,rfl⟩
    have h := cat p (ih (I (O l)))
    rw [endT] at h
    exact clock (by nb []) h

theorem westD (n : Nat) (l r : W) : Pass (2*n) ⟨d,T n l,O r⟩ ⟨d,l,O (V n r)⟩ := by
  induction n generalizing r with
  | zero => exact refl _
  | succ n ih =>
    have p : Pass 2 ⟨d,T (n+1) l,O r⟩ ⟨d,T n l,O (O (I r))⟩ := by
      change Pass 2 ⟨d,I (O (T n l)),O r⟩ _
      cases T n l <;> cases r <;> exact ⟨rfl,rfl⟩
    have h := cat p (ih (O (I r)))
    rw [endV] at h
    exact clock (by nb []) h

theorem westB (n : Nat) (l r : W) : Pass (2*n) ⟨b,V n l,I r⟩ ⟨b,l,I (T n r)⟩ := by
  induction n generalizing r with
  | zero => exact refl _
  | succ n ih =>
    have p : Pass 2 ⟨b,V (n+1) l,I r⟩ ⟨b,V n l,I (I (O r))⟩ := by
      cases r <;> exact ⟨rfl,rfl⟩
    have h := cat p (ih (I (O r)))
    rw [endT] at h
    exact clock (by nb []) h

theorem westA (n : Nat) (l r : W) : Pass (2*n) ⟨a,V n l,I r⟩ ⟨a,l,I (U (2*n) r)⟩ := by
  induction n generalizing r with
  | zero => exact refl _
  | succ n ih =>
    have p : Pass 2 ⟨a,V (n+1) l,I r⟩ ⟨a,V n l,I (I (I r))⟩ := ⟨rfl,rfl⟩
    have h := cat p (ih (I (I r)))
    rw [endU,endU,show 2*n+1+1=2*(n+1) by nb []] at h
    exact clock (by nb []) h

theorem westC (n : Nat) (l r : W) : Pass (2*n) ⟨c,T n l,O r⟩ ⟨c,l,O (U (2*n) r)⟩ := by
  induction n generalizing r with
  | zero => exact refl _
  | succ n ih =>
    have p : Pass 2 ⟨c,T (n+1) l,O r⟩ ⟨c,T n l,O (I (I r))⟩ := by
      change Pass 2 ⟨c,I (O (T n l)),O r⟩ _
      cases T n l <;> cases r <;> exact ⟨rfl,rfl⟩
    have h := cat p (ih (I (I r)))
    rw [endU,endU,show 2*n+1+1=2*(n+1) by nb []] at h
    exact clock (by nb []) h
end BMO.Tape
