module

public import BMO5.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fatal progressions and local obstructions

Local charts may have varying moduli and cutoffs. In particular, arbitrary
behaviour in strips shrinking to finitely many exceptional points is allowed.
-/

@[expose] public section

open Filter Topology Set
namespace BMO

/-- A public finite path can be given as an ordinary list of successive
counters (here a function restricted to `0, …, t`). -/
theorem Run.sequence {t a b : ℕ} (p : Run t a b) :
    ∃ x : ℕ → ℕ, x 0 = a ∧ x t = b ∧ ∀ i < t, Edge (x i) (x (i+1)) := by
  induction p with
  | root x => exact ⟨fun _ => x, rfl, rfl, by simp⟩
  | @more t a b c p e ih =>
    obtain ⟨x,hx,ht,step⟩ := ih
    refine ⟨fun i => if i ≤ t then x i else c, by simp [hx], by simp, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · simpa [ht] using e
    · simpa [lt.le, Nat.succ_le_of_lt lt] using step i lt

namespace Chart

theorem Cong.rem {m a b : ℕ} (c : Cong m a b) : a % m = b % m := by
  obtain ⟨i,j,e⟩ := c
  simpa only [Nat.add_mul_mod_self_left] using congrArg (· % m) e

private theorem gridInside {l u : ℝ} (hl : 0 ≤ l) (lu : l < u) (hu : u ≤ 1) :
    ∃ a b : ℕ, a < b ∧ l * b ≤ a ∧ (a : ℝ) + 1 ≤ u * b := by
  obtain ⟨b,hb⟩ := exists_nat_gt (2/(u-l))
  have e : 2 < (b : ℝ) * (u-l) := (div_lt_iff₀ (by linarith)).mp hb
  let a := ⌊l * b⌋₊ + 1
  have up : (a : ℝ) + 1 ≤ u * b := by
    unfold a
    push_cast
    linarith [Nat.floor_le (show 0 ≤ l * b by positivity)]
  refine ⟨a,b,?_,?_,up⟩
  · apply (Nat.cast_lt (α := ℝ)).mp
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) b)]
  · simpa [a] using (Nat.lt_floor_add_one (l * b)).le

/-- Any real open subinterval and any joint residues, along an infinite
arithmetic progression. Both the stopping time and the level gain are fixed. -/
theorem fatalProgression (M κ w N : ℕ) (hm : 0 < M) {l u : ℝ}
    (hl : 0 ≤ l) (lu : l < u) (hu : u ≤ 1) :
    ∃ j s t g : ℕ, N ≤ j ∧ 0 < s ∧ 0 < t ∧ 0 < g ∧ ∀ n : ℕ,
      let k := j + s*n
      k % M = κ % M ∧ ∃ v : ℕ, v % M = w % M ∧ 0 < v ∧ v + 2 ≤ A k ∧
        (v : ℝ) / A k ∈ Ioo l u ∧ Run t (H k + v) (H (k+g)) := by
  obtain ⟨a,b,ab,la,bu⟩ := gridInside hl lu hu
  obtain ⟨word,j,s,large,stride,all⟩ := allCells M a b κ w N hm ab
  have sizes : 0 < len word ∧ 0 < gain word := by
    clear all
    induction word <;> simp [len,gain]
    omega
  refine ⟨j,s,len word,gain word,large,stride,sizes.1,sizes.2,?_⟩
  intro n
  obtain ⟨ck,v,cv,lo,hi,lower,upper,path⟩ := all n
  let k := j + s*n
  have x : (a : ℝ) * A k < b * (v : ℝ) := by exact_mod_cast lower
  have y : (b : ℝ) * v < ((a : ℝ) + 1) * A k := by exact_mod_cast upper
  have p := scale_pos k
  have q : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  refine ⟨ck.rem, v, cv.rem, lo, hi, ⟨(lt_div_iff₀ p).mpr ?_, (div_lt_iff₀ p).mpr ?_⟩, path⟩
  · apply lt_of_mul_lt_mul_left _ q.le
    linarith only [x, mul_le_mul_of_nonneg_right la p.le]
  · apply lt_of_mul_lt_mul_left _ q.le
    linarith only [y, mul_le_mul_of_nonneg_right bu p.le]

/-- Local constancy in normalized position at all but finitely many points.
Only the labels of the level, scale and distance are retained. -/
def LocalCharts (S : ℕ → Prop) (E : Set ℝ) : Prop :=
  ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ E → ∃ (l u : ℝ) (M N : ℕ), l < r ∧ r < u ∧ 0 < M ∧
    ∀ k j v w : ℕ, N ≤ k → N ≤ j → j % M = k % M → A j % M = A k % M →
      w % M = v % M → 0 < v → v + 2 ≤ A k → 0 < w → w + 2 ≤ A j →
      (v : ℝ) / A k ∈ Ioo l u → (w : ℝ) / A j ∈ Ioo l u → S (H k + v) → S (H j + w)

/-- Follow a closed set without postulating that the return map is total. -/
theorem trajectory_of_closed {S : ℕ → Prop} (c : Closed S) {x : ℕ} (hx : S x) :
    ∃ k v : ℕ → ℕ, H (k 0) + v 0 = x ∧ Trajectory k v ∧ ∀ i, S (H (k i) + v i) := by
  have step (a : Subtype S) : ∃ b : Subtype S, Edge a.val b.val := by
    obtain ⟨b,e,hb⟩ := c _ a.property
    exact ⟨⟨b,hb⟩,e⟩
  choose f hf using step
  let y (i : ℕ) := f^[i] (⟨x,hx⟩ : Subtype S)
  have e (i : ℕ) : Edge (y i).val (y (i+1)).val := by
    unfold y
    rw [Function.iterate_succ_apply']
    exact hf _
  choose k v rep pos cap update using fun i => rowOf (e i)
  refine ⟨k, v, (rep 0).symm, ⟨pos, cap, ?_⟩, ?_⟩
  · intro i
    rw [← rep]
    exact update i
  · intro i
    rw [← rep]
    exact (y i).property

/-- An occupied point of sufficiently high level forces a whole local
chart to contain a fatal preimage with the same three residue labels. -/
private theorem obstruction {S : ℕ → Prop} (c : Closed S) {k v : ℕ → ℕ}
    (h : Trajectory k v) (mem : ∀ i, S (H (k i) + v i)) {r : ℝ}
    (cl : MapClusterPt r atTop (position k v)) (interior : r ∈ Ioo (0 : ℝ) 1)
    {E : Set ℝ} (charts : LocalCharts S E) (away : r ∉ E) : False := by
  obtain ⟨l,u,M,N,lr,ru,hm,transfer⟩ := charts r interior away
  obtain ⟨start,p,hp,phase⟩ := periodA hm
  have visits := mapClusterPt_iff_frequently.mp cl (Ioo l u) (Ioo_mem_nhds lr ru)
  obtain ⟨i,inside,large⟩ := (visits.and_eventually
    (h.escape.eventually (eventually_ge_atTop (max N start)))).exists
  have hN : N ≤ k i := (le_max_left _ _).trans large
  have hs : start ≤ k i := (le_max_right _ _).trans large
  have interval : max 0 l < min 1 u := lt_trans (max_lt interior.1 lr) (lt_min interior.2 ru)
  obtain ⟨j,s,t,g,up,_,_,_,fatal⟩ := fatalProgression (M*p) (k i) (v i) (k i)
    (Nat.mul_pos hm hp) (le_max_left _ _) interval (min_le_left _ _)
  have z := fatal 0
  simp only [mul_zero, add_zero] at z
  obtain ⟨lev,w,res,lo,hi,win,path⟩ := z
  have congr {a b : ℕ} (eq : a % (M*p) = b % (M*p)) : a % M = b % M :=
    Nat.ModEq.of_dvd (dvd_mul_right M p) (show Nat.ModEq (M*p) a b from eq)
  have power : A j % M = A (k i) % M := by
    obtain ⟨n,e⟩ := (Nat.modEq_iff_dvd' up).mp (show Nat.ModEq (M*p) (k i) j from lev.symm)
    have same : j = k i + p * (M*n) := by rw [← Nat.mul_assoc, Nat.mul_comm p M, ← e]; omega
    rw [same]
    exact (phaseMultiple (k := k i) (p := p) (fun z hz => phase z (hs.trans hz)) (M*n)).rem
  have here : (w : ℝ) / A j ∈ Ioo l u :=
    ⟨lt_of_le_of_lt (le_max_right _ _) win.1, lt_of_lt_of_le win.2 (min_le_right _ _)⟩
  exact evade c path (transfer (k i) j (v i) w hN (hN.trans up) (congr lev) power
    (congr res) (h.pos i) (h.cap i) lo hi inside here (mem i))

/-- The chart obstruction persists with arbitrary exceptions on shrinking
strips around a finite set of real cuts, not just on the cuts themselves. -/
theorem noLocalTrap {S : ℕ → Prop} (c : Closed S) {E : Set ℝ} (fin : E.Finite)
    (charts : LocalCharts S E) : ∀ x, ¬ S x := by
  intro x hx
  obtain ⟨k,v,_,h,mem⟩ := trajectory_of_closed c hx
  obtain ⟨r,⟨⟨lo,hi⟩,cl⟩,away⟩ := h.accumulation.exists_notMem_finite ((fin.insert 0).insert 1)
  simp only [mem_insert_iff, not_or] at away
  exact obstruction c h mem cl ⟨lo.lt_of_ne (Ne.symm away.2.1), hi.lt_of_ne away.1⟩ charts away.2.2

end Chart
end BMO
