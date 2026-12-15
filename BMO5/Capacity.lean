module

public import BMO5.Arith
public import BMO5.Balance

@[expose] public section

set_option genInjectivity false

namespace BMO
open Grid

/- A finite pigeonhole argument for a relation, not an assumed choice of
   representatives. Remove one occupied column, closing the gap by hand. -/
theorem injectCount (n B : Nat) (R : Nat → Nat → Prop)
    (covers : ∀ i, i<n → ∃ j, j<B ∧ R i j)
    (disjoint : ∀ i k j, i<n → k<n → R i j → R k j → i=k) : n≤B := by
  induction n generalizing B R with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨c,l,p⟩ := covers n (Nat.lt_succ_self _)
    cases B with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ b =>
      let S (i j : Nat) := (j<c ∧ R i j) ∨ (c≤j ∧ R i (j+1))
      have small {i : Nat} (h : i<n) : i<n+1 := by nb [h]
      have cover (i : Nat) (h : i<n) : ∃ j, j<b ∧ S i j := by
        obtain ⟨j,u,v⟩ := covers i (small h)
        cases Nat.lt_trichotomy j c with
        | inl a => exact ⟨j,by nb [a,l],.inl ⟨a,v⟩⟩
        | inr a =>
          cases a with
          | inl e =>
            subst j
            have g := disjoint i n c (small h) (Nat.lt_succ_self _) v p
            exact False.elim (Nat.not_le_of_gt h (Nat.le_of_eq g.symm))
          | inr r =>
            obtain ⟨k,d⟩ := Nat.le.dest r
            change c+1+k=j at d
            have eq : c+k+1=j := by nb [d]
            exact ⟨c+k,by nb [d,u],.inr ⟨by nb [],by rw [eq];exact v⟩⟩
      apply Nat.succ_le_succ (ih b S cover ?_)
      intro i k j a r u v
      cases u with
      | inl x =>
        cases v with
        | inl y => exact disjoint _ _ _ (small a) (small r) x.2 y.2
        | inr y => exact False.elim (Nat.not_le_of_gt x.1 y.1)
      | inr x =>
        cases v with
        | inl y => exact False.elim (Nat.not_le_of_gt y.1 x.1)
        | inr y => exact disjoint _ _ _ (small a) (small r) x.2 y.2
end BMO
