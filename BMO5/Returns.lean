module

public import BMO5.Interface
public import BMO5.Obstacles

/-!
# Scope of the reduction

Equivalences only. Neither side of the equivalence for a particular blank
start is asserted. A fatal return is reaching the state F reading zero.
-/

@[expose] public section

namespace BMO

def InfiniteFrom (x : ℕ) : Prop :=
  ∃ k v : ℕ → ℕ, H (k 0) + v 0 = x ∧ Trajectory k v

theorem infinite_iff (x : ℕ) : InfiniteFrom x ↔ ¬ ∃ j, Reach x (H j) := by
  constructor
  · rintro ⟨k,v,rfl,h⟩ ⟨j,t,path⟩
    let S := Set.range (fun i => H (k i) + v i)
    have c : Chart.Closed (· ∈ S) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨_, h.edge i, Set.mem_range_self (i+1)⟩
    exact Chart.evade c path (Set.mem_range_self 0)
  · intro safe
    have c : Chart.Closed (Reach x) := by
      intro y hy
      cases next y with
      | halt j e => exact False.elim (safe ⟨j,e ▸ hy⟩)
      | move z e => exact ⟨z,e,Tape.extend hy e⟩
    obtain ⟨k,v,e,h,_⟩ := Chart.trajectory_of_closed c (x := x) ⟨0,.root _⟩
    exact ⟨k,v,e,h⟩

namespace Tape
open Q

def Stops (table : Table) : Prop := ∃ n, (run table n).1 = 5 ∧ (run table n).2 0 = false

theorem Represents.correspondence {table : Table} {code : Q → ℕ} {mirror : Bool}
    (rep : Represents table code mirror) (final : ∀ q, code q = 5 ↔ q = f)
    {q : Q} (init : code q = 0) {x i : ℕ} (pos : 0 < x) (start : Pass i (blank q) (Mark x)) :
    (¬ Stops table) ↔ InfiniteFrom x := by
  have endState (s : C) : ((encode code mirror s).1 = 5 ∧ (encode code mirror s).2 0 = false) ↔
      halt s = true := by
    have head : (encode code mirror s).2 0 = read s.r := by cases mirror <;> rfl
    rw [head, show (encode code mirror s).1 = code s.q from rfl, final]
    cases s with
    | mk q l r => cases q <;> simp [halt]
  rw [infinite_iff, ← halting pos start]
  unfold Stops
  simp_rw [rep.orbit init, endState]

theorem blank_returns :
    ((¬ Stops t50372) ↔ InfiniteFrom 1) ∧
    ((¬ Stops t87254) ↔ InfiniteFrom 2) ∧
    ((¬ Stops t167198) ↔ InfiniteFrom 3) := by
  refine ⟨check50372.correspondence ?_ rfl (by decide) startB,
    check87254.correspondence ?_ rfl (by decide) startD,
    check167198.correspondence ?_ rfl (by decide) startA⟩
  all_goals intro q; cases q <;> simp [fromB, fromD, standard]

end Tape
end BMO
