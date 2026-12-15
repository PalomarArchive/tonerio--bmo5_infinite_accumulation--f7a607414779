module

public import BMO5.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Punctured accumulation

A temporal cluster point could in principle be an isolated value visited
infinitely often. Such visits force a *punctured* accumulation point one
return later. Each of these has at most three possible antecedents.
-/

@[expose] public section

open Filter Topology Set
namespace BMO.Trajectory
variable {k v : ℕ → ℕ} (h : Trajectory k v)
include h

private theorem displaced {x y : ℝ} {d i : ℕ} (hx : position k v i = x)
    (hd : digit k i = d) (hy : (2 : ℝ)^d * y = 3*x + 1 - (2 : ℝ)^d) :
    position k v (i+1) - y = ((k (i+1) : ℝ) + 2) / A (k (i+1)) := by
  have u := h.update i
  have f := h.scale i
  rw [hd] at f
  have t : (v i : ℝ) = x * A (k i) := (div_eq_iff (scale_pos _).ne').mp hx
  apply (eq_div_iff (scale_pos _).ne').mpr
  rw [sub_mul, position, div_mul_cancel₀ _ (scale_pos _).ne', f]
  rw [f] at u
  linear_combination u + 3 * t - (A (k i) : ℝ) * hy

private theorem strict_successor {x : ℝ} {d : ℕ}
    (often : ∃ᶠ i in atTop, position k v i = x ∧ digit k i = d) :
    ∃ y ∈ Icc (0 : ℝ) 1, AccPt y (𝓟 (range (position k v))) ∧
      (2 : ℝ)^d * y = 3*x + 1 - (2 : ℝ)^d := by
  let y := (3*x + 1 - (2 : ℝ)^d) / (2 : ℝ)^d
  have hy : (2 : ℝ)^d * y = 3*x + 1 - (2 : ℝ)^d := mul_div_cancel₀ _ (by positivity)
  have acc : AccPt y (𝓟 (range (position k v))) := by
    apply accPt_iff_nhds.mpr
    intro U hu
    obtain ⟨ε,he,small⟩ := Metric.mem_nhds_iff.mp hu
    have lim := h.negligible.comp (tendsto_add_atTop_nat 1)
    obtain ⟨i,⟨hx,hd⟩,less⟩ := (often.and_eventually (lim.eventually (gt_mem_nhds he))).exists
    have upper : ((k (i+1) : ℝ) + 5) / A (k (i+1)) < ε := less
    have shift := h.displaced hx hd hy
    have pos : 0 < position k v (i+1) - y := by rw [shift]; exact div_pos (by positivity) (scale_pos _)
    refine ⟨_, ⟨small ?_, mem_range_self (i+1)⟩, (sub_pos.mp pos).ne'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos pos, shift]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) (scale_pos _).le) upper
  refine ⟨y, ?_, acc, hy⟩
  apply closure_minimal _ isClosed_Icc acc.clusterPt.mem_closure
  rintro _ ⟨i,rfl⟩
  exact Ioo_subset_Icc_self (h.inside i)

/-- Infinitely many accumulation points even for the *set* of values,
not counting infinitely many visits to a single isolated value. -/
theorem distinct_accumulation :
    {r ∈ Icc (0 : ℝ) 1 | AccPt r (𝓟 (range (position k v)))}.Infinite := by
  let F := {r ∈ Icc (0 : ℝ) 1 | AccPt r (𝓟 (range (position k v)))}
  let back (p : ℕ × ℝ) := ((2 : ℝ)^p.1 * p.2 - 1 + (2 : ℝ)^p.1) / 3
  intro fin
  change F.Finite at fin
  obtain ⟨x,⟨hx,cl⟩,outside⟩ := h.accumulation.exists_notMem_finite
    (fin.union (((finite_Iic 2).prod fin).image back))
  have exactHits : ∃ᶠ i in atTop, position k v i = x := by
    by_contra no
    have avoid : ∀ᶠ i in atTop, position k v i ≠ x := not_frequently.mp no
    apply outside
    left
    refine ⟨hx, accPt_iff_nhds.mpr ?_⟩
    intro U hu
    obtain ⟨i,hi,ne⟩ := ((mapClusterPt_iff_frequently.mp cl U hu).and_eventually avoid).exists
    exact ⟨_, ⟨hi, mem_range_self _⟩, ne⟩
  have pick : ∃ d ∈ Iic (2 : ℕ), ∃ᶠ i in atTop, position k v i = x ∧ digit k i = d := by
    by_contra! bad
    have all := (eventually_all_finite (finite_Iic _)).mpr bad
    obtain ⟨i,hi,stop⟩ := (exactHits.and_eventually all).exists
    exact stop _ (h.small_digit i) hi rfl
  obtain ⟨d,hd,often⟩ := pick
  obtain ⟨y,hy,acc,e⟩ := h.strict_successor often
  apply outside
  right
  refine ⟨(d,y), ⟨hd,hy,acc⟩, ?_⟩
  dsimp only [back]
  linarith

end BMO.Trajectory
