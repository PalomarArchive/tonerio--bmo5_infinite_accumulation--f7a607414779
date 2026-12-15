module

public import BMO5.Distinct
public import BMO5.Returns

/-! The return dynamics, fatal paths and the literal blank machines. -/

@[expose] public section

namespace BMO

theorem infiniteFrom_iff (x : ℕ) : InfiniteFrom x ↔
    ∃ k v : ℕ → ℕ, H (k 0) + v 0 = x ∧
      ∀ i, 0 < v i ∧ v i + 2 ≤ A (k i) ∧ H (k (i+1)) + v (i+1) + 3 = A (k i) + 3*v i := by
  constructor
  · rintro ⟨k,v,e,h⟩
    exact ⟨k,v,e,fun i => ⟨h.pos i, h.cap i, h.step i⟩⟩
  · rintro ⟨k,v,e,h⟩
    exact ⟨k,v,e, fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩

end BMO
