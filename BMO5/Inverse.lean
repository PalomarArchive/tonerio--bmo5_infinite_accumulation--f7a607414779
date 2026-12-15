module

public import BMO5.Forest

@[expose] public section

set_option genInjectivity false

namespace BMO
open Grid Trit

/- Both partial functions return a witness or a refutation. No search result
   in this file depends on a postulated oracle. -/
inductive Next (x : Nat) : Type where
  | halt (j : Nat) (why : x = H j)
  | move (y : Nat) (why : Edge x y)

def locate (x : Nat) : (fuel k : Nat) → H k ≤ x → x ≤ k+fuel → Next x
  | 0,k,lo,bnd => .halt k (Nat.le_antisymm (by nb [bnd,floorA k,(baseH k).symm]) lo)
  | fuel+1,k,lo,bnd =>
    if e : x=H k then .halt k e else
    if u : x < H (k+1) then
      let r := x-(H k+1)
      have hr : r+(H k+1)=x := subAdd (by
        cases Nat.lt_or_ge (H k) x with
        | inl h => exact h
        | inr h => exact False.elim (e (Nat.le_antisymm h lo)))
      .move (A k+3*r) ⟨k,r,by nb [hr,u,pitch k],by nb [hr.symm,baseH k],rfl⟩
    else locate x fuel (k+1) (Nat.le_of_not_gt u) (by nb [bnd])

def next (x : Nat) : Next x := locate x x 0 (Nat.zero_le x) (by nb [])

theorem fatalIff (x : Nat) : (∀ y, ¬ Edge x y) ↔ ∃ j, x=H j := by
  constructor
  · intro h
    cases next x with
    | halt j e => exact ⟨j,e⟩
    | move y e => exact False.elim (h y e)
  · rintro ⟨j,rfl⟩
    exact stop j
end BMO
