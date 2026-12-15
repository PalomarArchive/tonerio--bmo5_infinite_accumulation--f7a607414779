module

public import BMO5.Aperiodic
import Mathlib.Tactic.Linarith

/-!
# Compactness and rigidity of a finite limit set

`MapClusterPt` is the usual sequential notion: each neighbourhood is
visited at arbitrarily late times. Nearest points need not be unique.
-/

@[expose] public section

open Filter Topology Set
namespace BMO

def limits (z : ℕ → ℝ) : Set ℝ := {r ∈ Icc (0 : ℝ) 1 | MapClusterPt r atTop z}

/-- A sequence in a compact interval approaches its limit set. Choose
one nearest point at each time, breaking ties arbitrarily. -/
private theorem approximate {z : ℕ → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (fin : (limits z).Finite) :
    ∃ r : ℕ → ℝ, (∀ i, r i ∈ limits z) ∧ Tendsto (fun i => z i - r i) atTop (𝓝 0) := by
  have visits : ∃ᶠ i in atTop, z i ∈ Icc (0 : ℝ) 1 := (Eventually.of_forall hz).frequently
  obtain ⟨x,hx,hcx⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently visits
  have near (i : ℕ) : ∃ y ∈ limits z, ∀ t ∈ limits z, |z i - y| ≤ |z i - t| := by
    exact fin.isCompact.exists_isMinOn ⟨x,hx,hcx⟩ (f := fun y => |z i - y|)
      ((continuous_const.sub continuous_id).abs.continuousOn)
  choose r mem best using near
  refine ⟨r, mem, Metric.tendsto_nhds.2 ?_⟩
  intro ε he
  let K := Icc (0 : ℝ) 1 ∩ ⋂ t ∈ limits z, {y : ℝ | ε ≤ |y - t|}
  have comp : IsCompact K := isCompact_Icc.inter_right (isClosed_biInter fun t _ =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  simp only [Real.dist_eq, sub_zero]
  by_contra bad
  have often : ∃ᶠ i in atTop, ε ≤ |z i - r i| := by
    simpa only [not_eventually, not_lt] using bad
  have hits : ∃ᶠ i in atTop, z i ∈ K := often.mono fun i hi =>
    ⟨hz i, mem_iInter₂.mpr fun t ht => hi.trans (best i t ht)⟩
  obtain ⟨y,hy,cl⟩ := comp.exists_mapClusterPt_of_frequently hits
  have far : ε ≤ |y - y| := mem_iInter₂.mp hy.2 y ⟨hy.1, cl⟩
  exact he.not_ge (by simpa using far)

namespace Trajectory
variable {k v : ℕ → ℕ} (h : Trajectory k v)
include h

/-- For each fixed triple of candidate states and increment, the
recurrence residual is constant on occurrences and tends to zero.
Finitely many triples allow a common starting index. -/
private theorem exact_tail {L : Set ℝ} (fin : L.Finite) {r : ℕ → ℝ}
    (mem : ∀ i, r i ∈ L) (lim : Tendsto (fun i => slope k v i - r i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Tracks k r i := by
  have triples : ∀ᶠ i in atTop, ∀ x ∈ L, ∀ y ∈ L, ∀ d ∈ Iic (2 : ℕ),
      r i = x → r (i+1) = y → digit k i = d → Tracks k r i := by
    refine (eventually_all_finite fin).mpr fun x _ => ?_
    refine (eventually_all_finite fin).mpr fun y _ => ?_
    refine (eventually_all_finite (finite_Iic _)).mpr fun d _ => ?_
    let b := 3 * x + 1 - (2 : ℝ)^d - (2 : ℝ)^d * y
    have tends : Tendsto (fun i => (2 : ℝ)^d * (slope k v (i+1) - r (i+1)) -
        3 * (slope k v i - r i)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((lim.comp (tendsto_add_atTop_nat 1)).const_mul ((2 : ℝ)^d)).sub (lim.const_mul 3)
    by_cases eq : 0 = b
    · refine Eventually.of_forall fun i ex ey ed => ?_
      unfold Tracks
      rw [ex,ey,ed]
      unfold b at eq
      linarith
    · filter_upwards [tends.eventually (eventually_ne_nhds eq)] with i bad ex ey ed
      exfalso
      apply bad
      have e := h.tracks i
      unfold Tracks at e
      rw [ed] at e
      rw [ex,ey]
      unfold b
      linarith
  exact triples.mono fun i t => t _ (mem i) _ (mem (i+1)) _ (h.small_digit i) rfl rfl rfl

/-- A repeated exact slope forces a repeated choice of branch and hence
all future slopes, including at the endpoint `1/3`. -/
private theorem deterministic_tail {N : ℕ} (upper : ∀ i ≥ N, slope k v i ≤ 1)
    {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) (eq : slope k v i = slope k v j) :
    digit k i = digit k j ∧ slope k v (i+1) = slope k v (j+1) := by
  have d : digit k i = digit k j := by
    rw [h.branch i (upper _ hi) (upper _ (by omega)),
      h.branch j (upper _ hj) (upper _ (by omega)), eq]
  refine ⟨d, mul_left_cancel₀ (show (2 : ℝ)^digit k j ≠ 0 by positivity) ?_⟩
  have a := h.tracks i
  unfold Tracks at a
  rw [eq, d] at a
  exact a.trans (h.tracks j).symm

private theorem finite_cycle {N : ℕ} {L : Set ℝ} (fin : L.Finite)
    (mem : ∀ i ≥ N, slope k v i ∈ L) (upper : ∀ i ≥ N, slope k v i ≤ 1) : False := by
  have := fin.to_subtype
  let f : ℕ → L := fun i => ⟨_, mem (N+i) (by omega)⟩
  obtain ⟨a,b,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have ordered : ∃ i j, N ≤ i ∧ i < j ∧ slope k v i = slope k v j := by
    have same : slope k v (N+a) = slope k v (N+b) := congrArg Subtype.val e
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨_,_,by omega,by omega,same⟩
    · exact ⟨_,_,by omega,by omega,same.symm⟩
  obtain ⟨i,j,hi,lt,same⟩ := ordered
  let p := j-i
  have cycle (t : ℕ) : slope k v (i+t) = slope k v (i+t+p) := by
    induction t with
    | zero => simpa [p, Nat.add_sub_of_le lt.le] using same
    | succ t ih =>
      rw [← Nat.add_assoc, show i+t+1+p=i+t+p+1 by omega]
      exact (h.deterministic_tail upper (by omega) (by omega) ih).2
  apply h.aperiodic i p (by unfold p; omega)
  intro n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (h.deterministic_tail upper (by omega) (by omega) (cycle t)).1.symm

/-- Every infinite return trajectory has infinitely many normalized limit points. -/
theorem accumulation : (limits (position k v)).Infinite := by
  intro fin
  obtain ⟨r,mem,near⟩ := approximate (fun i => Ioo_subset_Icc_self (h.inside i)) fin
  have lim : Tendsto (fun i => slope k v i - r i) atTop (𝓝 0) := by
    simpa only [sub_add_sub_cancel, add_zero] using h.close.add near
  obtain ⟨N,eqn⟩ := eventually_atTop.1 (h.exact_tail fin mem lim)
  have tail (i : ℕ) (hi : N ≤ i) : slope k v i ∈ limits (position k v) := by
    have b (j : ℕ) (_ : i ≤ j) : 0 ≤ r j ∧ r j ≤ 2 :=
      ⟨(mem j).1.1, (mem j).1.2.trans (by norm_num)⟩
    rw [h.unique b (fun j hj => eqn j (hi.trans hj))]
    exact mem i
  exact h.finite_cycle fin tail (fun i hi => (tail i hi).1.2)

end Trajectory
end BMO
