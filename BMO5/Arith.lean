module


@[expose] public section

set_option genInjectivity false

/- Natural-number proof combinators. The term builder in Balance is *not*
   part of the logical dependency graph. -/
namespace Grid

theorem dist (a b c : Nat) : (a + b) * c = a*c + b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem assoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem strip {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr k => exact k
  | inl k => exact False.elim ((Nat.not_le_of_gt (Nat.add_lt_add_right k c)) h)

theorem cancel {a b c : Nat} (h : a+c = b+c) : a = b :=
  Nat.le_antisymm (strip (Nat.le_of_eq h)) (strip (Nat.le_of_eq h.symm))

theorem uncross (a b c d : Nat) (h : c ≤ d) (k : a+d ≤ b+c) : a ≤ b :=
  strip (Nat.le_trans (Nat.add_le_add_left h a) k)

theorem uncrossEq (a b c d : Nat) (h : c = d) (k : a+d = b+c) : a = b := by
  rw [h] at k
  exact cancel k

theorem joinEq (a b c d : Nat) (h : a=b) (k : c=d) : a+c=b+d := by rw [h,k]
theorem joinMul (a b c d : Nat) (h : a=b) (k : c=d) : a*c=b*d := by rw [h,k]
theorem relay (a b c : Nat) (h : a=b) (k : b=c) : a=c := h.trans k
theorem doneEq (a b c : Nat) (h : a=c) (k : b=c) : a=b := h.trans k.symm
theorem doneLe (a b c d : Nat) (h : a=c) (k : b=d) (e : c ≤ d) : a ≤ b := by rw [h,k]; exact e

theorem atom (x : Nat) : x = x*1*1+0 := by rw [Nat.mul_one, Nat.mul_one, Nat.add_zero]
theorem num (x : Nat) : x = 1*x+0 := (Nat.one_mul x).symm

theorem prodL (a b c d : Nat) (h : b*c = d) : (a*b)*c = a*d := by rw [assoc,h]
theorem prodR (a b c d : Nat) (h : a*c = d) : a*(b*c) = b*d := by
  rw [← assoc, Nat.mul_comm a b, assoc,h]
theorem coeff (a b c d e : Nat) (h : a*c = e) : (a*b)*(c*d) = e*(b*d) := by
  rw [← h, assoc, ← assoc b c, Nat.mul_comm b c, assoc c b, assoc]

theorem sumL (a b c d : Nat) (h : b+c=d) : (a+b)+c = a+d := by rw [Nat.add_assoc,h]
theorem sumR (a b c d : Nat) (h : a+c=d) : a+(b+c) = b+d := by rw [Nat.add_left_comm,h]
theorem sumEq (a b c d e f : Nat) (h : c+e=f) : (a*b+c)+(a*d+e) = a*(b+d)+f := by
  rw [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm c, h, Nat.add_assoc]

theorem row (a b c d e : Nat) (h : a*b=d) (k : a*c=e) : a*(b+c)=d+e := by
  rw [Nat.mul_add,h,k]
theorem mat (a b c d e f : Nat) (h : a*c=d) (k : b*c=e) (l : d+e=f) : (a+b)*c=f := by
  rw [dist,h,k,l]

theorem skip (a b c : Nat) (h : a ≤ c) : a ≤ b+c := Nat.le_trans h (Nat.le_add_left c b)
theorem keep (a b c d e : Nat) (h : b ≤ d) (k : c ≤ e) : a*b+c ≤ a*d+e :=
  Nat.add_le_add (Nat.mul_le_mul_left a h) k

theorem mulE (x : Nat) {a b : Nat} (h : a=b) : x*a=x*b := congrArg (x*·) h

theorem mulL (x : Nat) {a b : Nat} (h : a≤b) : x*a≤x*b := Nat.mul_le_mul_left x h

end Grid
