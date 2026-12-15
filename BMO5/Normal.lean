module

public import BMO5.Machine

@[expose] public section

set_option genInjectivity false

namespace BMO.Tape
open Q

/- `noCommonTape` is an inequality of list configurations. Here we rule out
   differences consisting only of a different number of implicit blanks. -/
def Normal : W → Prop
  | [] => True
  | t :: w => put t w = t :: w ∧ Normal w

theorem keepI {w : W} (h : Normal w) : Normal (I w) := ⟨rfl,h⟩
theorem keepO {w : W} (h : Normal w) : Normal (O w) := by
  cases w with
  | nil => exact True.intro
  | cons => exact ⟨rfl,h⟩
theorem keepPut (t : Bool) {w : W} (h : Normal w) : Normal (put t w) := by
  cases t with
  | true => exact keepI h
  | false => exact keepO h
theorem keepPop {w : W} (h : Normal w) : Normal (pop w) := by
  cases w with
  | nil => exact True.intro
  | cons => exact h.2

def Clean (s : C) := Normal s.l ∧ Normal s.r

theorem cleanStep {s : C} (h : Clean s) : Clean (step s) := by
  cases s with
  | mk q l r =>
    change Normal l ∧ Normal r at h
    have lft (p : Q) (b : Bool) : Clean (left p b l r) :=
      ⟨keepPop h.1,keepPut _ (keepPut _ (keepPop h.2))⟩
    have rgt (p : Q) (b : Bool) : Clean (right p b l r) := ⟨keepPut _ h.1,keepPop h.2⟩
    cases q <;> unfold step <;> dsimp only <;> cases read r <;>
      first | exact lft _ _ | exact rgt _ _ | exact h

theorem cleanWalk (n : Nat) {s : C} (h : Clean s) : Clean (walk n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih (cleanStep h)

def bit : Nat → W → Bool | 0,w => read w | n+1,w => bit n (pop w)

theorem extWord (x y : W) (p : Normal x) (q : Normal y)
    (e : ∀ n, bit n x=bit n y) : x=y := by
  have rebuild (s : W) (h : Normal s) : put (read s) (pop s)=s := by
    cases s with
    | nil => rfl
    | cons => exact h.1
  have allZero (w : W) (h : Normal w) (z : ∀ n, bit n w=bit n []) : w=[] := by
    induction w with
    | nil => rfl
    | cons u w ih =>
      have r : w=[] := ih h.2 (fun n => z (n+1))
      have s := rebuild (u::w) h
      change put u w=u::w at s
      have g : u=false := z 0
      rw [← s,g,r];rfl
  induction x generalizing y with
  | nil => exact (allZero _ q (fun n => (e n).symm)).symm
  | cons u x ih =>
    have e0 : u=read y := e 0
    have eq : x=pop y := ih _ p.2 (keepPop q) (fun n => e (n+1))
    have r : put u x=put (read y) (pop y) := by rw [e0,eq]
    exact p.1.symm.trans (r.trans (rebuild y q))

def EqualTape (s t : C) := s.q=t.q ∧ (∀ n, bit n s.l=bit n t.l) ∧ (∀ n, bit n s.r=bit n t.r)

theorem extBlank {p q : Q} {i j : Nat}
    (e : EqualTape (walk i (blank p)) (walk j (blank q))) :
    walk i (blank p)=walk j (blank q) := by
  have x : Clean (walk i (blank p)) := cleanWalk i ⟨True.intro,True.intro⟩
  have y : Clean (walk j (blank q)) := cleanWalk j ⟨True.intro,True.intro⟩
  have join (s t : C) (u : Clean s) (v : Clean t) (w : EqualTape s t) : s=t := by
    have q := w.1
    have l := extWord _ _ u.1 v.1 w.2.1
    have r := extWord _ _ u.2 v.2 w.2.2
    cases s; cases t; dsimp only at q l r; cases q; cases l; cases r; rfl
  exact join _ _ x y e

theorem noncoalescence (m n : Nat) :
    (¬ EqualTape (walk m (blank b)) (walk n (blank d))) ∧
    (¬ EqualTape (walk m (blank b)) (walk n (blank a))) ∧
    (¬ EqualTape (walk m (blank d)) (walk n (blank a))) := by
  obtain ⟨p,q,r⟩ := noCommonTape m n
  exact ⟨fun e => p (extBlank e),fun e => q (extBlank e),fun e => r (extBlank e)⟩
end BMO.Tape
