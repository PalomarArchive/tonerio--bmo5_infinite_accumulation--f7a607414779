module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Relation

public import BMO5

@[expose] public section

namespace BMO5
open Set Filter Topology

/-- Infinitely many subsequential limits, and infinitely many accumulation
points even when considering only the set of distinct values. -/
theorem infinite_accumulation (k v : ℕ → ℕ) :
    let A := fun j : ℕ => 5 * 2^j
    let H := fun j : ℕ => A j - (j+5)
    let z := fun i : ℕ => (v i : ℝ) / A (k i)
    (∀ i, 0 < v i ∧ v i + 2 ≤ A (k i) ∧
      H (k (i+1)) + v (i+1) + 3 = A (k i) + 3 * v i) →
    {r ∈ Icc (0 : ℝ) 1 | MapClusterPt r atTop z}.Infinite ∧
    {r ∈ Icc (0 : ℝ) 1 | AccPt r (𝓟 (range z))}.Infinite := by
  intro A H z steps
  have h : BMO.Trajectory k v :=
    ⟨fun i => (steps i).1, fun i => (steps i).2.1, fun i => (steps i).2.2⟩
  exact ⟨h.accumulation, h.distinct_accumulation⟩

/-- Every proposed positive period of the level increments fails arbitrarily late. -/
theorem aperiodic (k v : ℕ → ℕ) :
    let A := fun j : ℕ => 5 * 2^j
    let H := fun j : ℕ => A j - (j+5)
    (∀ i, 0 < v i ∧ v i + 2 ≤ A (k i) ∧
      H (k (i+1)) + v (i+1) + 3 = A (k i) + 3 * v i) →
    ∀ N p : ℕ, 0 < p → ∃ i ≥ N, k (i+p+1) - k (i+p) ≠ k (i+1) - k i := by
  intro A H steps N p hp
  have h : BMO.Trajectory k v :=
    ⟨fun i => (steps i).1, fun i => (steps i).2.1, fun i => (steps i).2.2⟩
  by_contra! repeated
  exact h.aperiodic N p hp repeated

/-- No closed binary block with positive gain meets the BMO5 integer
observations at both ends. The two cyclic coordinates are real numbers. -/
theorem no_periodic_shadow (k d : ℕ → ℕ) (α r : ℕ → ℝ) (p u v : ℕ)
    (gain : k 0 < k p) (ha : 0 ≤ α 0) (hr : 0 ≤ r 0)
    (steps : ∀ j < p, d j ≤ 1 ∧ k (j+1) = k j + d j ∧
      3 * α j = d j + α (j+1) ∧ (2 : ℝ)^d j * r (j+1) = 3*r j + 1 - (2 : ℝ)^d j)
    (close_a : α p = α 0) (close_r : r p = r 0)
    (first : ((2*u+k 0+2 : ℕ) : ℝ) + 3 * α 0 = (2 : ℝ)^(k 0+1) * (5 * r 0))
    (last : ((2*v+k p+2 : ℕ) : ℝ) + 3 * α p = (2 : ℝ)^(k p+1) * (5 * r p)) : False := by
  apply BMO.Rotation.noBlock k d α r 0 p u v
  · simpa using gain
  · exact ha
  · exact hr
  · intro j _ hj
    exact steps j (by simpa using hj)
  · simpa using close_a
  · simpa using close_r
  · exact first
  · simpa using last

/-- In any real subinterval and for any residues of level and distance,
there are actual fatal paths on a whole progression of arbitrarily high
levels. Their length t and level gain g are uniform along the progression. -/
theorem fatal_progressions (M κ w N : ℕ) (hm : 0 < M) (l u : ℝ)
    (hl : 0 ≤ l) (lu : l < u) (hu : u ≤ 1) :
    let A := fun j : ℕ => 5 * 2^j
    let H := fun j : ℕ => A j - (j+5)
    let step := fun x y : ℕ => ∃ j v, x = H j + v ∧ 0 < v ∧ v + 2 ≤ A j ∧ y + 3 = A j + 3*v
    ∃ j s t g : ℕ, N ≤ j ∧ 0 < s ∧ 0 < t ∧ 0 < g ∧ ∀ n : ℕ,
      let k := j + s*n
      k % M = κ % M ∧ ∃ v : ℕ, v % M = w % M ∧ 0 < v ∧ v + 2 ≤ A k ∧
        (v : ℝ) / A k ∈ Ioo l u ∧ ∃ x : ℕ → ℕ, x 0 = H k + v ∧ x t = H (k+g) ∧
          (∀ i < t, step (x i) (x (i+1))) ∧ ∀ y, ¬ step (x t) y := by
  intro A H step
  obtain ⟨j,s,t,g,large,stride,len,gain,all⟩ :=
    BMO.Chart.fatalProgression M κ w N hm hl lu hu
  refine ⟨j,s,t,g,large,stride,len,gain,?_⟩
  intro n k
  obtain ⟨lev,v,res,lo,hi,win,path⟩ := all n
  obtain ⟨x,x0,xt,run⟩ := path.sequence
  refine ⟨lev,v,res,lo,hi,win,x,x0,xt,fun i lt => (BMO.edge_iff _ _).mp (run i lt),?_⟩
  intro y next
  exact BMO.stop _ y (xt ▸ (BMO.edge_iff _ _).mpr next)

/-- No nonempty forward-closed set is locally determined by residues
off a finite set of real cuts. Modulus and cutoff may vary locally. -/
theorem noChartTrap (S : ℕ → Prop) (E : Set ℝ) (fin : E.Finite) :
    let A := fun j : ℕ => 5 * 2^j
    let H := fun j : ℕ => A j - (j+5)
    let step := fun x y : ℕ => ∃ j v, x = H j + v ∧ 0 < v ∧ v + 2 ≤ A j ∧ y + 3 = A j + 3*v
    (∀ x, S x → ∃ y, step x y ∧ S y) →
    (∀ r ∈ Ioo (0 : ℝ) 1, r ∉ E → ∃ (l u : ℝ) (M N : ℕ), l < r ∧ r < u ∧ 0 < M ∧
      ∀ k j v w : ℕ, N ≤ k → N ≤ j → j % M = k % M → A j % M = A k % M →
        w % M = v % M → 0 < v → v + 2 ≤ A k → 0 < w → w + 2 ≤ A j →
        (v : ℝ) / A k ∈ Ioo l u → (w : ℝ) / A j ∈ Ioo l u → S (H k + v) → S (H j + w)) →
    ∀ x, ¬ S x := by
  intro A H step closed charts
  apply BMO.Chart.noLocalTrap _ fin charts
  intro x hx
  obtain ⟨y,e,hy⟩ := closed x hx
  exact ⟨y,(BMO.edge_iff _ _).mpr e,hy⟩

/-- The three reduced orbits in the unshifted coordinate n = x − 1
have no value in common pairwise, allowing any two finite return times. -/
theorem counter_separation (z : ℕ) :
    let A := fun j : ℕ => 5 * 2^j
    let H := fun j : ℕ => A j - (j+5)
    let step := fun n m : ℕ => ∃ j, H j < n+1 ∧ n+1 < H (j+1) ∧
      m + 2*A j = 3*n + 3*j + 14
    let visits := fun n => Relation.ReflTransGen step n z
    ¬ (visits 4 ∧ visits 1) ∧ ¬ (visits 4 ∧ visits 10) ∧ ¬ (visits 1 ∧ visits 10) := by
  intro A H step visits
  have shift {n m} (p : Relation.ReflTransGen step n m) : BMO.Reach (n+1) (m+1) := by
    induction p with
    | refl => exact ⟨0,.root _⟩
    | tail _ e ih => exact BMO.Tape.extend ih ((BMO.coordinate _ _).mpr e)
  obtain ⟨a,b,c⟩ := BMO.disjoint (z+1)
  exact ⟨fun e => a ⟨shift e.2, shift e.1⟩, fun e => c ⟨shift e.1, shift e.2⟩,
    fun e => b ⟨shift e.1, shift e.2⟩⟩

/-- From the three literal blank starts, no two normalized configurations
coincide, even at independent times. Also, avoiding F0 is equivalent to
an infinite return trajectory from the corresponding shifted counter.
States A through F are 0 through 5; the tape is indexed from the head,
positive to the right. Entries are in A0, A1, ..., F1 order. -/
theorem blank_dynamics :
    let R := fun (v : Bool) (q : ℕ) => some (v, (1 : ℤ), q)
    let L := fun (v : Bool) (q : ℕ) => some (v, (-1 : ℤ), q)
    let t50372 := [R true 1, L false 3, L true 2, R false 0, R true 0, L true 1,
      L true 0, L true 4, R true 5, L false 2, none, R false 4]
    let t87254 := [R true 1, R true 4, L true 2, R false 0, R true 3, L false 1,
      L true 1, R true 2, L true 5, R false 3, none, L false 4]
    let t167198 := [R true 1, L true 2, R true 2, L false 3, L true 0, R false 1,
      L true 1, L true 4, R true 5, L false 0, none, R false 4]
    let step := fun (table : List (Option (Bool × ℤ × ℕ))) (s : ℕ × (ℤ → Bool)) =>
      (table.getD (2*s.1 + (s.2 0).toNat) none).elim s fun m =>
        (m.2.2, fun i => if i + m.2.1 = 0 then m.1 else s.2 (i + m.2.1))
    let run := fun table (n : ℕ) => (step table)^[n] (0, fun _ => false)
    let B := fun i => let s := run t50372 i; (([1,2,0,3,4,5] : List ℕ).getD s.1 s.1, s.2)
    let D := fun i => let s := run t87254 i; (([3,1,2,0,4,5] : List ℕ).getD s.1 s.1, fun z => s.2 (-z))
    let stops := fun table => ∃ n, (run table n).1 = 5 ∧ (run table n).2 0 = false
    let A := fun j : ℕ => 5 * 2^j
    let H := fun j : ℕ => A j - (j+5)
    let infiniteFrom := fun x => ∃ k v : ℕ → ℕ, H (k 0) + v 0 = x ∧
      ∀ i, 0 < v i ∧ v i + 2 ≤ A (k i) ∧ H (k (i+1)) + v (i+1) + 3 = A (k i) + 3*v i
    (∀ i j : ℕ, B i ≠ D j ∧ B i ≠ run t167198 j ∧ D i ≠ run t167198 j) ∧
    ((¬ stops t50372) ↔ infiniteFrom 1) ∧ ((¬ stops t87254) ↔ infiniteFrom 2) ∧
    ((¬ stops t167198) ↔ infiniteFrom 3) := by
  intro R L t50372 t87254 t167198 step run B D stops A H infiniteFrom
  obtain ⟨b,d,a⟩ := BMO.Tape.blank_returns
  exact ⟨BMO.Tape.separate_tables, b.trans (BMO.infiniteFrom_iff 1),
    d.trans (BMO.infiniteFrom_iff 2), a.trans (BMO.infiniteFrom_iff 3)⟩

end BMO5
