module

public import BMO5.Rotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# From real rotational coordinates to the integer obstruction

First clear the odd denominator of the slope; *then* infer parity of the
weight. The second cancellation uses the denominator of the ternary
coordinate, not the possibly nonunit scale `2^q - 1`.
-/

@[expose] public section

namespace BMO.Rotation

/-- A rational with denominator prime to `m` is integral if multiplication
by `m` gives the nonnegative difference of two integers. -/
private theorem extract {x : ℝ} {m d c u v : ℕ} (hx : 0 ≤ x) (hm : 0 < m)
    (cp : m.Coprime d) (frac : (d : ℝ) * x = c)
    (diff : (v : ℝ) = u + m * x) :
    ∃ n : ℕ, x = n ∧ v = u + m*n ∧ d*n = c := by
  have uv : u ≤ v := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [diff]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hx)
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le uv
  have e : (b : ℝ) = m * x := by rw [eb, Nat.cast_add] at diff; exact add_left_cancel diff
  have f : d*b = m*c := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    rw [e, ← frac]
    ring
  obtain ⟨n,hn⟩ := cp.dvd_of_dvd_mul_left (show m ∣ d*b from ⟨c,f⟩)
  have en : x = n := by
    have pos : (0 : ℝ) < m := by exact_mod_cast hm
    apply mul_left_cancel₀ pos.ne'
    rw [← e, hn, Nat.cast_mul]
  refine ⟨n, en, by rw [eb, hn], ?_⟩
  rw [en] at frac
  exact_mod_cast frac

private theorem oddGap {p q : ℕ} (lo : 0 < q) (le : 2^q ≤ 3^p) :
    Nat.Coprime 2 (3^p - 2^q) := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  obtain ⟨t,e⟩ := odd3 p
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
  rw [pow_succ] at le ⊢
  omega

private theorem ternaryGap {p : ℕ} (pos : 0 < p) : Nat.Coprime 3 (3^p - 1) := by
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have : 0 < 3^r := by positivity
  rw [pow_succ]
  omega

private theorem reducePower (j q l : ℕ) (dq : 2^q = 1 + (2^q - 1)) :
    ∃ b : ℕ, 2^(j+q*l) = 2^j + (2^q-1)*b := by
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨b,e⟩ := ih
    refine ⟨b + 2^(j+q*l), ?_⟩
    rw [Nat.mul_succ, ← add_assoc, pow_add]
    calc
      _ = 2^(j+q*l) * (1 + (2^q - 1)) := congrArg (2^(j+q*l) * ·) dq
      _ = 2^(j+q*l) + (2^q-1)*2^(j+q*l) := by ring
      _ = _ := by rw [mul_add, ← add_assoc, ← e]

/-- Reducing the level modulo the block gain changes the offset by an
*even* multiple of the working scale. -/
private theorem wrap {k q R S u : ℕ} (par : ∃ t, q = 2*t)
    (eq : 2^(k+1)*R = (2^q-1)*(2*u+k+2) + 3*S) : aligned (2^q-1) S R (k%q) := by
  let j := k % q
  let l := k / q
  have ek : k = j + q*l := (Nat.mod_add_div k q).symm
  have pos : 0 < 2^q := by positivity
  obtain ⟨b,eb⟩ := reducePower j q l (by omega)
  rw [← ek] at eb
  obtain ⟨t,et⟩ := par
  have ek' : k = j + 2*t*l := by rw [← et]; exact ek
  refine ⟨b*R, u+1+t*l, ?_⟩
  change 2*2^j*R + 2*(b*R)*(2^q-1) = 3*S + j*(2^q-1) + 2*(u+1+t*l)*(2^q-1)
  rw [pow_succ, eb, ek'] at eq
  calc
    _ = (2^j + (2^q-1)*b)*2*R := by ring
    _ = _ := by rw [eq]; ring

/-- No periodic block can carry the observed real solution at two
successive visits. No primitivity, parity or integrality hypotheses. -/
theorem noRealCycle (w : Word) (k u v : ℕ) (α r : ℝ) (pos : 0 < ones w)
    (hα : 0 ≤ α) (hr : 0 ≤ r)
    (fa : (3 : ℝ)^w.length * α = a w + α)
    (fr : (3 : ℝ)^w.length * r = c w + (2 : ℝ)^ones w * r)
    (first : ((2*u+k+2 : ℕ) : ℝ) + 3*α = (2 : ℝ)^(k+1) * (5*r))
    (second : ((2*v+(k+ones w)+2 : ℕ) : ℝ) + 3*α =
      (2 : ℝ)^(k+1) * (2 : ℝ)^ones w * (5*r)) : False := by
  let q := ones w
  let D := 2^q - 1
  have qpos : 0 < q := pos
  have pp := lt_of_lt_of_le pos (more w)
  have big : 2^q ≤ 3^w.length := le_trans (Nat.pow_le_pow_right (by decide) (more w))
    (Nat.pow_le_pow_left (by decide) _)
  have one : 1 ≤ 2^q := (low qpos).le
  have Dcast : (D : ℝ) = (2 : ℝ)^q - 1 := by
    unfold D
    rw [Nat.cast_sub one]
    push_cast
    rfl
  have Rfrac : ((3^w.length - 2^q : ℕ) : ℝ) * (5 * D * r) = ((5*D*c w : ℕ) : ℝ) := by
    rw [Nat.cast_sub big]
    push_cast
    change (3 : ℝ)^w.length * r = c w + (2 : ℝ)^q * r at fr
    linear_combination 5 * (D : ℝ) * fr
  have Rdiff : ((2*v+(k+q)+2 : ℕ) : ℝ) = ((2*u+k+2 : ℕ) : ℝ) +
      ((2^(k+1) : ℕ) : ℝ) * (5 * D * r) := by
    rw [Dcast, Nat.cast_pow, Nat.cast_ofNat]
    change ((2*v+(k+q)+2 : ℕ) : ℝ) + 3*α = (2 : ℝ)^(k+1) * (2 : ℝ)^q * (5*r) at second
    linear_combination second - first
  obtain ⟨R, er, gap, eqR⟩ := extract (by positivity) (by positivity)
    ((oddGap qpos big).pow_left (k+1)) Rfrac Rdiff
  have even : ∃ t, q = 2*t := by
    rw [pow_succ] at gap
    have : 2^k * 2 * R = 2 * (2^k * R) := by ring
    rw [this] at gap
    exact ⟨q/2, by omega⟩
  have Afrac : ((3^w.length - 1 : ℕ) : ℝ) * (D * α) = ((D*a w : ℕ) : ℝ) := by
    rw [Nat.cast_sub (one.trans big)]
    push_cast
    linear_combination (D : ℝ) * fa
  have Adiff : ((2^(k+1)*R : ℕ) : ℝ) = ((D*(2*u+k+2) : ℕ) : ℝ) + (↑(3 : ℕ) : ℝ) * (D * α) := by
    rw [Nat.cast_mul, ← er, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    linear_combination -(D : ℝ) * first
  obtain ⟨S, _, align, eqS⟩ := extract (by positivity) (by decide) (ternaryGap pp) Afrac Adiff
  exact noTicket w (k%q) S R pos (Nat.mod_lt _ qpos) even
    (eqS.trans (Nat.mul_comm _ _)) (eqR.trans (Nat.mul_comm _ _)) (wrap even align)

/-- Expand a finite stretch of binary digits in chronological order.
The power of two in the second numerator counts preceding rises. -/
private theorem expand (k d : ℕ → ℕ) (α r : ℕ → ℝ) (i n : ℕ)
    (steps : ∀ j, i ≤ j → j < i+n → d j ≤ 1 ∧ k (j+1) = k j + d j ∧
      3 * α j = d j + α (j+1) ∧ (2 : ℝ)^d j * r (j+1) = 3*r j + 1 - (2 : ℝ)^d j) :
    ∃ w : Word, w.length = n ∧ k (i+n) = k i + ones w ∧
    (3 : ℝ)^n * α i = a w + α (i+n) ∧
    (3 : ℝ)^n * r i = c w + (2 : ℝ)^ones w * r (i+n) := by
  induction n generalizing i with
  | zero => exact ⟨[], by simp [ones, a, c]⟩
  | succ n ih =>
    obtain ⟨w, len, lev, ea, er⟩ := ih (i+1) (fun j _ _ => steps j (by omega) (by omega))
    obtain ⟨bit,step,sa,sr⟩ := steps i le_rfl (by omega)
    rw [show i+(n+1) = i+1+n by omega]
    rcases (show d i = 0 ∨ d i = 1 by omega) with zero | one
    · rw [zero] at step sa sr
      norm_num at sa sr
      refine ⟨false :: w, by simp [len], by rw [ones]; omega, ?_, ?_⟩
      · rw [a, pow_succ]
        linear_combination (3 : ℝ)^n * sa + ea
      · rw [c, ones, pow_succ]
        linear_combination er - (3 : ℝ)^n * sr
    · rw [one] at step sa sr
      norm_num at sa sr
      refine ⟨true :: w, by simp [len], by rw [ones]; omega, ?_, ?_⟩
      · rw [a, len, pow_succ]
        push_cast
        linear_combination (3 : ℝ)^n * sa + ea
      · rw [c, ones, len, pow_succ, pow_succ]
        push_cast
        linear_combination 2 * er - (3 : ℝ)^n * sr

/-- A finite cycle with positive level gain cannot close in both real
coordinates and satisfy the two integer observations. -/
theorem noBlock (k d : ℕ → ℕ) (α r : ℕ → ℝ) (i p u v : ℕ)
    (inc : k i < k (i+p)) (ha : 0 ≤ α i) (hr : 0 ≤ r i)
    (steps : ∀ j, i ≤ j → j < i+p → d j ≤ 1 ∧ k (j+1) = k j + d j ∧
      3 * α j = d j + α (j+1) ∧ (2 : ℝ)^d j * r (j+1) = 3*r j + 1 - (2 : ℝ)^d j)
    (ar : α (i+p) = α i) (rr : r (i+p) = r i)
    (first : ((2*u+k i+2 : ℕ) : ℝ) + 3 * α i = (2 : ℝ)^(k i+1) * (5 * r i))
    (last : ((2*v+k (i+p)+2 : ℕ) : ℝ) + 3 * α (i+p) =
      (2 : ℝ)^(k (i+p)+1) * (5 * r (i+p))) : False := by
  obtain ⟨w,len,lev,ea,er⟩ := expand k d α r i p steps
  rw [ar] at ea
  rw [rr] at er
  apply noRealCycle w (k i) u v (α i) (r i) (by omega) ha hr
    (len.symm ▸ ea) (len.symm ▸ er) first
  rw [ar, rr, lev, show k i + ones w + 1 = k i + 1 + ones w by omega, pow_add] at last
  exact last

end BMO.Rotation
