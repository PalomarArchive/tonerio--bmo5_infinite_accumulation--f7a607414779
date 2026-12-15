module

public import BMO5.ChartLift

@[expose] public section

set_option genInjectivity false

namespace BMO.Chart
open Grid Word

/- A terminal tail long enough to forget every incoming ternary residue.
   Its level can be chosen by the same three-adic lift. -/
def Perfect (w : Word) (k m : Nat) := ∀ u, Root w k u m

theorem rootStay {w : Word} {k m : Nat} (h : Perfect w k m) : Perfect (stay w) k m := by
  intro u
  obtain ⟨i,j,e⟩ := h (3*u+k+2)
  refine ⟨i,j,?_⟩
  rw [top,den,debt];nb [e]

theorem rootRise {w : Word} {k m : Nat} (h : Perfect w (k+1) m) (p : 1≤m) : Perfect (rise w) k m := by
  intro u
  obtain ⟨r,c⟩ := Nat.le.dest p
  obtain ⟨i,j,e⟩ := h (3*u+k+3+r*A k)
  rw [twice] at e
  refine ⟨i,j+den w*A k,?_⟩
  rw [top,den,debt]
  nb [e,mulE (den w*A k) c]

def wait : Nat → Word | 0 => last | n+1 => stay (wait n)

theorem waitDen (h : Nat) : den (wait h)=3*3^h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [wait,den,ih,Nat.pow_succ];nb []

theorem climbDown (k t m : Nat) (p : 1≤m) (h : ∃ w, Perfect w (k+t) m) : ∃ w, Perfect w k m := by
  induction t generalizing k with
  | zero => exact h
  | succ t ih =>
    rw [show k+(t+1)=k+1+t by nb []] at h
    obtain ⟨w,q⟩ := ih (k+1) h
    exact ⟨rise w,rootRise q p⟩

theorem threePos (h : Nat) : 1 ≤ 3^h := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih => rw [Nat.pow_succ];nb [ih]

theorem tailExists (k h : Nat) : ∃ w, Perfect w k (3^h) := by
  have gear : Gear k 1 2 := by
    refine ⟨⟨1,rfl⟩,A k,?_⟩
    change A (k+1+1)=_
    rw [twice,twice];nb []
  let w := wait h
  have z : Root w k 0 1 := ⟨debt w k,A k*top w,by nb []⟩
  obtain ⟨l,⟨s,e⟩,_,i,j,r⟩ := liftTo gear ⟨0,.inr rfl⟩ z h
  rw [Nat.mul_one] at r
  apply climbDown k (1*2*s) _ (threePos h)
  rw [← e]
  refine ⟨w,?_⟩
  intro u
  have a : den w=3*3^h := waitDen h
  exact ⟨i+3*u,j,by nb [r,mulE u a.symm]⟩

theorem expands (n : Nat) : (n+2)*2^n ≤ 2*3^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Nat.pow_succ,Nat.pow_succ];nb [mulL 3 ih]

end BMO.Chart
