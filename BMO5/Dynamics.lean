module

public import BMO5.Barrier
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unrestricted returns

The shifted counter is `H k + v`. In particular the endpoints are *not*
part of a return interval. We do not assume single-level crossings.
-/

@[expose] public section

open Filter Topology Set
namespace BMO

/-- Actual returns, at all times, specified by level and distance. -/
structure Trajectory (k v : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < v i
  cap : ∀ i, v i + 2 ≤ A (k i)
  step : ∀ i, H (k (i+1)) + v (i+1) + 3 = A (k i) + 3 * v i

def digit (k : ℕ → ℕ) (i : ℕ) : ℕ := k (i+1) - k i

noncomputable def position (k v : ℕ → ℕ) (i : ℕ) : ℝ := (v i : ℝ) / A (k i)

theorem edge_iff (x y : ℕ) : Edge x y ↔
    ∃ k v, x = H k + v ∧ 0 < v ∧ v + 2 ≤ A k ∧ y + 3 = A k + 3*v := by
  refine ⟨Chart.rowOf, ?_⟩
  rintro ⟨k, v, rfl, l, u, e⟩
  have : y = H k + (3*v + k + 2) := by have := baseH k; omega
  rw [this]
  exact Chart.stepOpen l u

theorem scale_pos (k : ℕ) : 0 < (A k : ℝ) := by
  have h : 0 < A k := by have := floorA k; omega
  exact_mod_cast h

namespace Trajectory
variable {k v : ℕ → ℕ} (h : Trajectory k v)
include h

theorem edge (i : ℕ) : Edge (H (k i) + v i) (H (k (i+1)) + v (i+1)) :=
  (edge_iff _ _).mpr ⟨_, _, rfl, h.pos i, h.cap i, h.step i⟩

theorem adjacent (i : ℕ) : k i ≤ k (i+1) ∧ k (i+1) ≤ k i + 2 :=
  Chart.adjacent rfl (h.step i) (h.cap i) rfl (h.cap (i+1)) (h.edge i)

theorem next (i : ℕ) : k (i+1) = k i + digit k i :=
  (Nat.add_sub_of_le (h.adjacent i).1).symm

theorem small_digit (i : ℕ) : digit k i ≤ 2 := by
  have := h.adjacent i
  unfold digit
  omega

theorem scale (i : ℕ) : (A (k (i+1)) : ℝ) = A (k i) * (2 : ℝ) ^ digit k i := by
  exact_mod_cast (congrArg A (h.next i)).trans (Chart.scaledA _ _)

theorem update (i : ℕ) : (v (i+1) : ℝ) + A (k (i+1)) =
    3 * v i + (k (i+1) : ℝ) + 2 + A (k i) := by
  have e : v (i+1) + A (k (i+1)) = 3 * v i + k (i+1) + 2 + A (k i) := by
    have := baseH (k (i+1))
    have := h.step i
    omega
  exact_mod_cast e

theorem inside (i : ℕ) : position k v i ∈ Ioo (0 : ℝ) 1 := by
  have p := scale_pos (k i)
  have l : (0 : ℝ) < v i := by exact_mod_cast h.pos i
  have u : (v i : ℝ) < A (k i) := by
    exact_mod_cast (show v i < A (k i) by have := h.cap i; omega)
  exact ⟨div_pos l p, (div_lt_one p).mpr u⟩

theorem escape : Tendsto k atTop atTop := by
  have grow (i : ℕ) : i ≤ H (k i) + v i := by
    induction i with
    | zero => omega
    | succ i ih => have := grows (h.edge i); omega
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (H b)] with i hi
  by_contra! lt
  exact (Chart.rangeLevel rfl (h.cap i)).not_ge ((monoH lt).trans (hi.trans (grow i)))

/-- Absorb the inhomogeneous terms by adding a linear function of the
level to the counter. The resulting quantity at most doubles per return. -/
theorem growth (i n : ℕ) : A (k (i+n)) ≤ (H (k i) + v i + 2*k i + 9) * 2^n := by
  let X := fun j => H (k j) + v j + 2*k j + 9
  have step (j : ℕ) : X (j+1) ≤ 2 * X j := by
    have := h.cap j
    have := h.step j
    have := baseH (k j)
    have := h.adjacent j
    unfold X
    omega
  have iter : X (i+n) ≤ X i * 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (step (i+n)).trans (by omega)
  refine le_trans ?_ iter
  unfold X
  have := baseH (k (i+n))
  omega

/-- Even a correction linear in the level is negligible after normalization. -/
theorem negligible : Tendsto (fun i => ((k i : ℝ) + 5) / A (k i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨b,hb⟩ := exists_nat_gt (1/ε)
  have be : 1 < (b : ℝ) * ε := (div_lt_iff₀ hε).mp hb
  obtain ⟨L, _, bank⟩ := Chart.capital Chart.Word.last b 0
  filter_upwards [h.escape.eventually (eventually_ge_atTop L)] with i hi
  have t := Chart.bankUp bank hi
  unfold Chart.Bank at t
  rw [Chart.debt, Chart.den] at t
  have g : (b : ℝ) * ((k i : ℝ) + 5) ≤ A (k i) := by
    have u : b * (k i + 5) ≤ A (k i) := le_trans (Nat.mul_le_mul (by omega) (by omega)) t
    exact_mod_cast u
  have pos : 0 < (k i : ℝ) + 5 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos pos (scale_pos _)), div_lt_iff₀ (scale_pos _)]
  nlinarith only [mul_lt_mul_of_pos_right be pos, mul_le_mul_of_nonneg_left g hε.le]

end Trajectory
end BMO
