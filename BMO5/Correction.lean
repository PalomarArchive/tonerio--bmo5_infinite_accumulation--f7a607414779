module

public import BMO5.Dynamics
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An exact bounded shadow, before taking any limit

Subtracting the linear level drift leaves a geometric series in the
*actual* future increments. This works even for a jump by two. The shadow
may exceed one; it is only on a periodic or finite-limit tail that we
place it in the unit interval.
-/

@[expose] public section

open Filter Topology Set
namespace BMO

noncomputable def alpha (k : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∑' t : ℕ, (digit k (i+t) : ℝ) / 3 * (1/3 : ℝ)^t

noncomputable def debt (k : ℕ → ℕ) (i : ℕ) : ℝ := ((k i : ℝ) + 2 + 3 * alpha k i) / 2

noncomputable def slope (k v : ℕ → ℕ) (i : ℕ) : ℝ := ((v i : ℝ) + debt k i) / A (k i)

/-- The exact homogeneous recurrence, without discarding the third branch. -/
def Tracks (k : ℕ → ℕ) (r : ℕ → ℝ) (i : ℕ) : Prop :=
  (2 : ℝ)^digit k i * r (i+1) = 3 * r i + 1 - (2 : ℝ)^digit k i

namespace Trajectory
variable {k v : ℕ → ℕ} (h : Trajectory k v)
include h

private theorem majorant (i t : ℕ) :
    (digit k (i+t) : ℝ) / 3 * (1/3 : ℝ)^t ≤ 2/3 * (1/3 : ℝ)^t := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have p : (digit k (i+t) : ℝ) ≤ 2 := by exact_mod_cast h.small_digit _
  linarith

private theorem converges (i : ℕ) :
    Summable (fun t => (digit k (i+t) : ℝ) / 3 * (1/3 : ℝ)^t) :=
  Summable.of_nonneg_of_le (by intro t; positivity) (h.majorant i)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

theorem alpha_bounds (i : ℕ) : alpha k i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg (fun t => by positivity), ?_⟩
  apply ((h.converges i).tsum_le_tsum (h.majorant i)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).trans
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem alpha_step (i : ℕ) : 3 * alpha k i = digit k i + alpha k (i+1) := by
  unfold alpha
  rw [(h.converges i).tsum_eq_zero_add, Nat.add_zero, pow_zero, mul_one, mul_add,
    ← tsum_mul_left]
  congr 1
  · ring
  · apply tsum_congr
    intro t
    rw [show i + (t+1) = i+1+t by omega, pow_succ]
    ring

theorem debt_bounds (i : ℕ) : 0 < debt k i ∧ debt k i ≤ (k i : ℝ) + 5 := by
  obtain ⟨lo,hi⟩ := h.alpha_bounds i
  unfold debt
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (k i)]

theorem debt_step (i : ℕ) : debt k (i+1) + k (i+1) + 2 = 3 * debt k i := by
  unfold debt
  have e : (k (i+1) : ℝ) = k i + (digit k i : ℝ) := by exact_mod_cast h.next i
  linarith [h.alpha_step i]

omit h in
theorem balance (k v : ℕ → ℕ) (i : ℕ) : A (k i) * slope k v i = v i + debt k i :=
  mul_div_cancel₀ _ (scale_pos _).ne'

theorem error (i : ℕ) : (v i : ℝ) - A (k i) * slope k v i = -debt k i ∧
    (v i : ℝ) - A (k i) * slope k v i < 0 := by
  rw [balance]
  constructor <;> linarith [(h.debt_bounds i).1]

/-- The discarded tail is bounded by a multiple of `(2/3)^n`. Thus the
negative error above is minus the discounted sum of the inhomogeneous terms. -/
theorem debt_series (i : ℕ) :
    HasSum (fun t : ℕ => ((k (i+t+1) : ℝ) + 2) * (1/3 : ℝ)^(t+1)) (debt k i) := by
  let C := H (k i) + v i + 2*k i + 9
  let tail (t : ℕ) := debt k (i+t) * (1/3 : ℝ)^t
  have vanishes : Tendsto tail atTop (𝓝 0) := by
    have lim : Tendsto (fun t : ℕ => (C : ℝ) * (2/3 : ℝ)^t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2/3 : ℝ))
        (by norm_num) (by norm_num)).const_mul (C : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
    · intro t
      exact mul_nonneg (h.debt_bounds _).1.le (by positivity)
    · intro t
      change debt k (i+t) * (1/3 : ℝ)^t ≤ (C : ℝ) * (2/3 : ℝ)^t
      rw [show (2/3 : ℝ) = 2 * (1/3) by norm_num, mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have g : (A (k (i+t)) : ℝ) ≤ (C : ℝ) * (2 : ℝ)^t := by exact_mod_cast h.growth i t
      have f : 5 * (k (i+t) : ℝ) + 5 ≤ A (k (i+t)) := by exact_mod_cast floorA _
      linarith [(h.debt_bounds (i+t)).2, Nat.cast_nonneg (α := ℝ) (k (i+t))]
  apply (hasSum_iff_tendsto_nat_of_nonneg (by intro t; positivity) _).mpr
  have tel (n : ℕ) : ∑ t ∈ Finset.range n, ((k (i+t+1) : ℝ) + 2) * (1/3 : ℝ)^(t+1) =
      debt k i - tail n := by
    induction n with
    | zero => simp [tail]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold tail
      rw [← Nat.add_assoc, pow_succ]
      linear_combination (1/3 : ℝ)^n / 3 * h.debt_step (i+n)
  simp_rw [tel]
  simpa using (tendsto_const_nhds (x := debt k i)).sub vanishes

theorem tracks (i : ℕ) : Tracks k (slope k v) i := by
  unfold Tracks
  apply mul_left_cancel₀ (scale_pos (k i)).ne'
  have b := balance k v (i+1)
  rw [h.scale i] at b
  have u := h.update i
  rw [h.scale i] at u
  linear_combination b + u + h.debt_step i - 3 * balance k v i

theorem slope_bounds (i : ℕ) : 0 < slope k v i ∧ slope k v i ≤ 2 := by
  have cap : (v i : ℝ) + 2 ≤ A (k i) := by exact_mod_cast h.cap i
  have low : 5 * (k i : ℝ) + 5 ≤ A (k i) := by exact_mod_cast floorA (k i)
  have d := h.debt_bounds i
  unfold slope
  refine ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) d.1) (scale_pos _),
    (div_le_iff₀ (scale_pos _)).mpr ?_⟩
  linarith [Nat.cast_nonneg (α := ℝ) (k i)]

theorem close : Tendsto (fun i => slope k v i - position k v i) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.negligible ?_ ?_
  · intro i
    simp only [slope, position, add_div, add_sub_cancel_left]
    exact (div_pos (h.debt_bounds i).1 (scale_pos _)).le
  · intro i
    simp only [slope, position]
    rw [add_div, add_sub_cancel_left]
    exact div_le_div_of_nonneg_right (h.debt_bounds i).2 (scale_pos _).le

/-- Bounded solutions of `Tracks` are unique on every infinite tail.
In the unnormalized coordinate, their distance grows by three per step. -/
theorem unique {r : ℕ → ℝ} {i : ℕ}
    (bound : ∀ j ≥ i, 0 ≤ r j ∧ r j ≤ 2) (eqn : ∀ j ≥ i, Tracks k r j) :
    slope k v i = r i := by
  let E (j : ℕ) := (A (k j) : ℝ) * (slope k v j - r j)
  have upd (j : ℕ) (hj : i ≤ j) : E (j+1) = 3 * E j := by
    unfold E
    rw [h.scale]
    have a := h.tracks j
    have b := eqn j hj
    unfold Tracks at a b
    linear_combination (A (k j) : ℝ) * a - (A (k j) : ℝ) * b
  have exp (t : ℕ) : E (i+t) = (3 : ℝ)^t * E i := by
    induction t with
    | zero => simp
    | succ t ih => rw [← Nat.add_assoc, upd (i+t) (by omega), ih, pow_succ]; ring
  let C := H (k i) + v i + 2*k i + 9
  have squeeze (t : ℕ) : |E i| ≤ 2 * (C : ℝ) * (2/3 : ℝ)^t := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos
      (show (0 : ℝ) < 3^t by positivity), ← abs_mul, ← exp]
    have g : (A (k (i+t)) : ℝ) ≤ (C : ℝ) * (2 : ℝ)^t := by exact_mod_cast h.growth i t
    have u := h.slope_bounds (i+t)
    have w := bound (i+t) (by omega)
    have d : |slope k v (i+t) - r (i+t)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    unfold E
    rw [abs_mul, abs_of_pos (scale_pos _)]
    exact (mul_le_mul_of_nonneg_left d (scale_pos _).le).trans (by linarith)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2/3 : ℝ))
    (by norm_num) (by norm_num)).const_mul (2 * (C : ℝ))
  have : |E i| ≤ 0 := by simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds lim squeeze
  exact sub_eq_zero.mp ((mul_eq_zero.mp (abs_nonpos_iff.mp this)).resolve_left (scale_pos _).ne')

/-- Positivity is strict at the successor. At the exact tie `3r = 1`
a rise would give zero, so only a stay is possible. -/
theorem branch (i : ℕ) (b : slope k v i ≤ 1) (c : slope k v (i+1) ≤ 1) :
    digit k i = if 3 * slope k v i ≤ 1 then 0 else 1 := by
  have p := (h.slope_bounds (i+1)).1
  have e := h.tracks i
  unfold Tracks at e
  have d := h.small_digit i
  rcases (show digit k i = 0 ∨ digit k i = 1 ∨ digit k i = 2 by omega) with u | u | u <;>
    rw [u] at e ⊢ <;> split <;> first | rfl | norm_num at e; linarith

end Trajectory
end BMO
