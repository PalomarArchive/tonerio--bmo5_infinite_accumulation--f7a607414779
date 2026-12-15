module

public import BMO5.Balance

@[expose] public section

set_option genInjectivity false

namespace BMO
open Grid

/- All counters in the logical development are shifted by one: x = n+1.
   This keeps h₀ = −1 as the genuine boundary 0, without truncation. -/
def A (j : Nat) := 5 * 2^j
def H (j : Nat) := A j - (j+5)

theorem subAdd {a b : Nat} (h : b ≤ a) : a-b+b=a := by
  obtain ⟨r,e⟩ := Nat.le.dest h
  rw [← e,Nat.add_comm b r]
  have p (i j : Nat) : i+j-j=i := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]
  rw [p]

theorem twice (k : Nat) : A (k+1) = 2*A k := by
  unfold A
  rw [Nat.pow_succ]
  nb []

theorem floorA (k : Nat) : 5*k+5 ≤ A k := by
  have h : k+1 ≤ 2^k := Nat.lt_two_pow_self
  unfold A
  nb [mulL 5 h]

theorem monoA {k l : Nat} (h : k ≤ l) : A k ≤ A l := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [twice]; nb [ih]

theorem baseH (k : Nat) : H k + (k+5) = A k := subAdd (by nb [floorA k])

theorem pitch (k : Nat) : H (k+1) + 1 = H k + A k := by
  have h := baseH (k+1)
  rw [twice] at h
  nb [h, (baseH k).symm]

theorem monoH {k l : Nat} (h : k ≤ l) : H k ≤ H l := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    change H k ≤ H (j+1)
    nb [ih, (pitch j).symm, floorA j]

/-- One *return*, not one microstep. -/
def Slice (k r x y : Nat) : Prop :=
  r+3 ≤ A k ∧ x+k+4 = A k+r ∧ y = A k+3*r

def Edge (x y : Nat) : Prop := ∃ k r, Slice k r x y

/-- Equivalence with the open-interval formula in the unshifted public map. -/
theorem coordinate (n v : Nat) : Edge (n+1) (v+1) ↔
    ∃ k, H k < n+1 ∧ n+1 < H (k+1) ∧ v+2*A k = 3*n+3*k+14 := by
  constructor
  · rintro ⟨k,r,lim,i,o⟩
    exact ⟨k, by nb [baseH k, i.symm],
      by nb [i,lim,(baseH k).symm,(pitch k).symm], by nb [o,mulE 3 i.symm]⟩
  · rintro ⟨k,l,u,e⟩
    obtain ⟨r,d⟩ := Nat.le.dest l
    change H k+1+r=n+1 at d
    have i : n+1+k+4 = A k+r := by nb [d.symm,baseH k]
    exact ⟨k,r,by nb [d,u,pitch k],i,by nb [e,mulE 3 i]⟩

theorem interval {k r x y : Nat} (a : Slice k r x y) : H k < x ∧ x < H (k+1) := by
  obtain ⟨lim,i,_⟩ := a
  exact ⟨by nb [baseH k, i.symm],by nb [i,lim,(baseH k).symm,(pitch k).symm]⟩

theorem stop (j y : Nat) : ¬ Edge (H j) y := by
  rintro ⟨k,r,h⟩
  obtain ⟨l,u⟩ := interval h
  cases Nat.lt_or_ge k j with
  | inl g => exact Nat.not_le_of_gt u (monoH g)
  | inr g => exact Nat.not_le_of_gt l (monoH g)

theorem grows {x y : Nat} (h : Edge x y) : x+4 ≤ y := by
  obtain ⟨k,r,_,i,o⟩ := h
  nb [i,o.symm]

theorem separated {k l r s x y z : Nat} (h : Slice k r x y) (g : Slice l s x z) : ¬ k < l :=
  fun c => Nat.not_le_of_gt (interval h).2 (Nat.le_trans (monoH c) (Nat.le_of_lt (interval g).1))

theorem deterministic {x y z : Nat} (h : Edge x y) (g : Edge x z) : y=z := by
  obtain ⟨k,r,h⟩ := h
  obtain ⟨l,s,g⟩ := g
  have hkl := Nat.le_antisymm (Nat.le_of_not_gt (separated g h)) (Nat.le_of_not_gt (separated h g))
  subst l
  obtain ⟨_,i,o⟩ := h
  obtain ⟨_,u,v⟩ := g
  nb [o,v.symm,mulE 3 i.symm,mulE 3 u]

inductive Trit where | z | a | b
open Trit

def turn : Trit → Trit | z => a | a => b | b => z
def val : Trit → Nat | z => 0 | a => 1 | b => 2
def tr : Nat → Trit | 0 => z | x+1 => turn (tr x)
def third : Nat → Nat
  | 0 => 0
  | x+1 => match tr x with
    | b => third x + 1
    | a => third x
    | z => third x

theorem divSpec (x : Nat) : x = 3*third x + val (tr x) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [tr,third]
    cases h : tr x <;> rw [h] at ih <;>
      dsimp only [val,turn] at ih ⊢ <;> nb [ih]

theorem skip3 (x : Nat) : tr (x+3) = tr x := by
  change turn (turn (turn (tr x))) = tr x
  cases tr x <;> rfl

theorem skipM (x r : Nat) : tr (x+3*r) = tr x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [show x+3*(r+1)=x+3*r+3 by nb [],skip3,ih]

theorem trEquiv {x y u v : Nat} (e : x+3*u=y+3*v) : tr x=tr y :=
  (skipM x u).symm.trans ((congrArg tr e).trans (skipM y v))

theorem color (j : Nat) : (tr (A j)=a ∧ tr (A (j+1))=b) ∨
    (tr (A j)=b ∧ tr (A (j+1))=a) := by
  induction j with
  | zero => exact .inr ⟨rfl,rfl⟩
  | succ j ih =>
    have e : tr (A (j+1+1)) = tr (A j) := by
      rw [twice,twice,show 2*(2*A j)=A j+3*A j by nb [],skipM]
    rw [e]
    cases ih with
    | inl p => exact .inr ⟨p.2,p.1⟩
    | inr p => exact .inl ⟨p.2,p.1⟩

theorem tag {k r x y : Nat} (h : Slice k r x y) : tr y = tr (A k) := by
  rw [h.2.2,skipM]

theorem missing {x y : Nat} (h : tr y=z) : ¬ Edge x y := by
  rintro ⟨k,r,p⟩
  have e := (tag p).symm.trans h
  cases color k with
  | inl c => cases c.1.symm.trans e
  | inr c => cases c.1.symm.trans e

theorem noOverlap {k l r s x y z : Nat} (h : Slice k r x z) (g : Slice l s y z) : ¬ k < l := by
  intro less
  cases Nat.lt_or_ge (k+1) l with
  | inl far =>
    have gap : A (k+1+1) ≤ A l := monoA far
    rw [twice,twice] at gap
    obtain ⟨lim,_,o⟩ := h
    obtain ⟨_,_,v⟩ := g
    have bad : 1 ≤ 0 := by nb [mulL 3 lim, gap, o, v.symm]
    exact Nat.not_succ_le_zero 0 bad
  | inr near =>
    have e : l=k+1 := Nat.le_antisymm near less
    subst l
    have conflict := (tag h).symm.trans (tag g)
    cases color k with
    | inl c => cases c.1.symm.trans (conflict.trans c.2)
    | inr c => cases c.1.symm.trans (conflict.trans c.2)

theorem unscale {a b : Nat} (e : 3*a=3*b) : a=b :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e) (by decide))
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e.symm) (by decide))

/-- Distinct valid inputs have distinct outputs, including at a two-level jump. -/
theorem injective {x y z : Nat} (h : Edge x z) (g : Edge y z) : x=y := by
  obtain ⟨k,r,h⟩ := h
  obtain ⟨l,s,g⟩ := g
  have e := Nat.le_antisymm (Nat.le_of_not_gt (noOverlap g h)) (Nat.le_of_not_gt (noOverlap h g))
  subst l
  obtain ⟨_,i,o⟩ := h
  obtain ⟨_,j,v⟩ := g
  have rs : r=s := unscale (by nb [o.symm,v])
  nb [i,j.symm,rs]

inductive Run : Nat → Nat → Nat → Prop where
  | root (x) : Run 0 x x
  | more {t x w y} : Run t x w → Edge w y → Run (t+1) x y

def Reach (x z : Nat) := ∃ t, Run t x z

theorem small {x y : Nat} (e : Edge x y) : 5 ≤ y := by
  obtain ⟨k,_,_,_,o⟩ := e
  nb [floorA k, o.symm]

theorem rootUnique {t u x y z : Nat} (a : x<5) (b : y<5)
    (p : Run t x z) (q : Run u y z) : x=y ∧ t=u := by
  induction p generalizing u with
  | root _ =>
    cases q with
    | root => exact ⟨rfl,rfl⟩
    | more _ e => exact False.elim (Nat.not_le_of_gt a (small e))
  | more _ f ih =>
    cases q with
    | root => exact False.elim (Nat.not_le_of_gt b (small f))
    | more r g =>
      cases injective f g
      have p := ih a r
      exact ⟨p.1,congrArg Nat.succ p.2⟩

theorem prepend {x y z t : Nat} (e : Edge x y) (r : Run t y z) : Run (t+1) x z := by
  induction r with
  | root => exact .more (.root _) e
  | more _ g ih => exact .more (ih e) g

theorem split {x y a b : Nat} (a0 : a<5) (b0 : b<5) (ab : a ≠ b)
    (p : Reach a x) (q : Reach b y) (z : Nat) : ¬ (Reach x z ∧ Reach y z) := by
  rintro ⟨⟨_,u⟩,⟨_,v⟩⟩
  have cat {i j m n r : Nat} (s : Run i m n) (w : Run j n r) : Run (i+j) m r := by
    induction w with
    | root => exact s
    | more _ g ih => exact .more (ih s) g
  obtain ⟨_,p⟩ := p
  obtain ⟨_,q⟩ := q
  exact ab (rootUnique a0 b0 (cat p u) (cat q v)).1

/-- All return times, not just a common prefix. 2,5,11 encode 1,4,10. -/
theorem disjoint (z : Nat) : (¬ (Reach 2 z ∧ Reach 5 z)) ∧
    (¬ (Reach 2 z ∧ Reach 11 z)) ∧ (¬ (Reach 5 z ∧ Reach 11 z)) := by
  have r : Reach 2 2 := ⟨0,.root _⟩
  have p : Reach 1 5 := ⟨1,.more (.root _) ⟨0,0,by decide,rfl,rfl⟩⟩
  have q : Reach 3 11 := ⟨1,.more (.root _) ⟨0,2,by decide,rfl,rfl⟩⟩
  exact ⟨split (by decide) (by decide) (by decide) r p z,
    split (by decide) (by decide) (by decide) r q z,
    split (by decide) (by decide) (by decide) p q z⟩
end BMO
