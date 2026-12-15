module

public import BMO5.Correction
public import BMO5.Gates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An ultimately periodic itinerary would produce a forbidden rotation

The period can start arbitrarily late and need not be minimal. In particular,
neither binarity nor a bound on the period is built into the hypothesis.
-/

@[expose] public section

open Filter Topology Set
namespace BMO.Trajectory
open Rotation
variable {k v : ℕ → ℕ} (h : Trajectory k v)
include h

/-- The time shift by a period is another bounded solution on the tail. -/
theorem repeat_slope {N p : ℕ} (period : ∀ i ≥ N, digit k (i+p) = digit k i)
    (i : ℕ) (hi : N ≤ i) : slope k v (i+p) = slope k v i := by
  symm
  apply h.unique (r := fun j => slope k v (j+p))
  · intro j _
    exact ⟨(h.slope_bounds _).1.le, (h.slope_bounds _).2⟩
  · intro j hj
    dsimp only [Tracks]
    rw [← period j (by omega), show j+1+p=j+p+1 by omega]
    exact h.tracks _

omit h in
private theorem repeat_alpha {N p : ℕ} (period : ∀ i ≥ N, digit k (i+p) = digit k i)
    (i : ℕ) (hi : N ≤ i) : alpha k (i+p) = alpha k i := by
  apply tsum_congr
  intro t
  rw [show i+p+t=i+t+p by omega, period (i+t) (by omega)]

/-- A repeated slope is no larger than one, although this need not hold
for the initial transient. -/
theorem repeat_le {N p : ℕ} (hp : 0 < p) (period : ∀ i ≥ N, digit k (i+p) = digit k i)
    (i : ℕ) (hi : N ≤ i) : slope k v i ≤ 1 := by
  by_contra! bad
  have lim := h.close.eventually (gt_mem_nhds (sub_pos.mpr bad))
  obtain ⟨n, hn⟩ := eventually_atTop.1 lim
  have e : slope k v (i + p*n) = slope k v i := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, h.repeat_slope period _ (by omega)]
      exact ih
  have le : n ≤ p*n := by simpa using Nat.mul_le_mul_right n hp
  have b : slope k v (i+p*n) - position k v (i+p*n) < slope k v i - 1 :=
    hn _ (by omega)
  linarith [(h.inside (i+p*n)).2]

omit h in
private theorem observation (k v : ℕ → ℕ) (i : ℕ) : ((2*v i+k i+2 : ℕ) : ℝ) + 3 * alpha k i =
    (2 : ℝ)^(k i+1) * (5 * slope k v i) := by
  have b := balance k v i
  unfold A debt at b
  push_cast at b ⊢
  rw [pow_succ]
  linear_combination -2 * b

/-- A positive period must include a net increase somewhere on the tail. -/
private theorem increasing_block (N p : ℕ) (hp : 0 < p) : ∃ i ≥ N, k i < k (i+p) := by
  by_contra! no
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h.escape.eventually (eventually_gt_atTop (k N)))
  have stuck (t : ℕ) : k (N+p*t) ≤ k N := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc]; exact (no _ (by omega)).trans ih
  have le : n ≤ p*n := by simpa using Nat.mul_le_mul_right n hp
  exact (hn (N+p*n) (by omega)).not_ge (stuck n)

/-- No positive period works on any tail. -/
theorem aperiodic (N p : ℕ) (hp : 0 < p) : ¬ ∀ i ≥ N, digit k (i+p) = digit k i := by
  intro period
  have upper := h.repeat_le hp period
  obtain ⟨i,hi,inc⟩ := h.increasing_block N p hp
  refine noBlock k (digit k) (alpha k) (slope k v) i p (v i) (v (i+p)) inc
    (h.alpha_bounds i).1 (h.slope_bounds i).1.le ?_ (repeat_alpha period i hi)
    (h.repeat_slope period i hi) (observation k v i) (observation k v (i+p))
  intro j hj _
  refine ⟨?_, h.next j, h.alpha_step j, h.tracks j⟩
  rw [h.branch j (upper _ (by omega)) (upper _ (by omega))]
  split <;> simp

end BMO.Trajectory
