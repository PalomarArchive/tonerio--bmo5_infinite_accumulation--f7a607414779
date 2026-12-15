module

public import BMO5.Forest

@[expose] public section

set_option genInjectivity false

namespace BMO
open Grid Trit

def P (t : Nat) := 2*3^t

theorem pStep (t : Nat) : P (t+1) = 3*P t := by unfold P; rw [Nat.pow_succ]; nb []

theorem powerAdd (i j : Nat) : 2^(i+j) = 2^i * 2^j := by
  induction j with
  | zero => rw [Nat.add_zero,Nat.pow_zero,Nat.mul_one]
  | succ j ih => rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ 2 j]; nb []

/-- Cubing supplies one more factor of three at every level. -/
theorem liftPower (t : Nat) : ∃ u, 2^(P t) = 1+3*3^t*u := by
  induction t with
  | zero => exact ⟨1,rfl⟩
  | succ t ih =>
    obtain ⟨u,h⟩ := ih
    refine ⟨u+3*3^t*u*u+3*3^t*3^t*u*u*u,?_⟩
    rw [show P (t+1)=P t+P t+P t by rw [pStep]; nb [],powerAdd,powerAdd,h,Nat.pow_succ]
    nb []

theorem strideA (t k q : Nat) : ∃ w, A (k+P t*q)=A k+3*3^t*w := by
  induction q with
  | zero => exact ⟨0,rfl⟩
  | succ q ih =>
    obtain ⟨v,h⟩ := ih
    obtain ⟨u,e⟩ := liftPower t
    have a : A (k+P t*q+P t) = A (k+P t*q) * 2^(P t) := by
      unfold A
      rw [powerAdd]
      nb []
    refine ⟨v+A (k+P t*q)*u,?_⟩
    rw [show k+P t*(q+1)=k+P t*q+P t by nb [],a,e]
    nb [h]
end BMO
