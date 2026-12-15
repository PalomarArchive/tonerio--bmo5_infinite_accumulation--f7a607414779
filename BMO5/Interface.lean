module

public import BMO5.Tables
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Int.Basic

/-!
# Literal six-state tables on an integer tape

States A through F are 0 through 5. A tape is a function on the integers,
indexed relative to the head. A movement by `d` puts the old site `i+d`
at the new site `i`. The undefined transition leaves everything unchanged.
-/

@[expose] public section

namespace BMO.Tape
open Q

abbrev Config := ℕ × (ℤ → Bool)
abbrev Entry := Option (Bool × ℤ × ℕ)
abbrev Table := List Entry

def goR (v : Bool) (q : ℕ) : Entry := some (v, 1, q)
def goL (v : Bool) (q : ℕ) : Entry := some (v, -1, q)

def t50372 : Table :=
  [goR true 1, goL false 3, goL true 2, goR false 0, goR true 0, goL true 1,
   goL true 0, goL true 4, goR true 5, goL false 2, none, goR false 4]

def t87254 : Table :=
  [goR true 1, goR true 4, goL true 2, goR false 0, goR true 3, goL false 1,
   goL true 1, goR true 2, goL true 5, goR false 3, none, goL false 4]

def t167198 : Table :=
  [goR true 1, goL true 2, goR true 2, goL false 3, goL true 0, goR false 1,
   goL true 1, goL true 4, goR true 5, goL false 0, none, goR false 4]

def shift (w : ℤ → Bool) (v : Bool) (d : ℤ) (i : ℤ) : Bool :=
  if i + d = 0 then v else w (i + d)

def advance (table : Table) (s : Config) : Config :=
  (table.getD (2*s.1 + (s.2 0).toNat) none).elim s fun m =>
    (m.2.2, shift s.2 m.1 m.2.1)

def run (table : Table) (n : ℕ) : Config := (advance table)^[n] (0, fun _ => false)

def site (s : C) : ℤ → Bool
  | .ofNat n => bit n s.r
  | .negSucc n => bit n s.l

private theorem put0 (v : Bool) (w : W) : bit 0 (put v w) = v := by
  cases v <;> cases w <;> rfl

private theorem putNext (v : Bool) (w : W) (n : ℕ) : bit (n+1) (put v w) = bit n w := by
  cases v <;> cases w <;> rfl

theorem shift_left (s : C) (q : Q) (v : Bool) :
    site (left q v s.l s.r) = shift (site s) v (-1) := by
  funext i
  unfold shift
  cases i with
  | ofNat n =>
    cases n with
    | zero => exact put0 (read s.l) _
    | succ n =>
      rw [show Int.ofNat (n+1) + -1 = Int.ofNat n by change (n : ℤ) + 1 + -1 = n; omega]
      cases n with
      | zero => exact (putNext _ _ 0).trans (put0 _ _)
      | succ n =>
        rw [ite_eq_right (by intro e; cases e)]
        exact (putNext _ _ (n+1)).trans (putNext _ _ n)
  | negSucc n =>
    rw [show Int.negSucc n + -1 = Int.negSucc (n+1) by omega, ite_eq_right (by omega)]
    rfl

theorem shift_right (s : C) (q : Q) (v : Bool) :
    site (right q v s.l s.r) = shift (site s) v 1 := by
  funext i
  unfold shift
  cases i with
  | ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by rfl, ite_eq_right (by intro e; cases e)]
    rfl
  | negSucc n =>
    cases n with
    | zero => exact put0 _ _
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega, ite_eq_right (by omega)]
      exact putNext _ _ _

def index (mirror : Bool) (z : ℤ) := if mirror then -z else z

def encode (code : Q → ℕ) (mirror : Bool) (s : C) : Config :=
  (code s.q, fun z => site s (index mirror z))

private theorem flip_shift (mirror : Bool) (w : ℤ → Bool) (v : Bool) (d : ℤ) :
    shift (fun z => w (index mirror z)) v (index mirror d) =
    fun z => shift w v d (index mirror z) := by
  cases mirror with
  | false => rfl
  | true =>
    funext z
    simp only [shift, index, ite_true]
    rw [show -(z + -d) = -z + d by omega]
    split <;> split <;> first | rfl | omega

def codeMove (code : Q → ℕ) (mirror : Bool) : Move → Entry
  | .L v q => some (v,index mirror (-1),code q)
  | .R v q => some (v,index mirror 1,code q)
  | .stop => none

def Represents (table : Table) (code : Q → ℕ) (mirror : Bool) : Prop :=
  ∀ q v, table.getD (2 * code q + v.toNat) none = codeMove code mirror (table167198 q v)

def standard : Q → ℕ | a => 0 | b => 1 | c => 2 | d => 3 | e => 4 | f => 5
def fromB : Q → ℕ | a => 2 | b => 0 | c => 1 | d => 3 | e => 4 | f => 5
def fromD : Q → ℕ | a => 3 | b => 1 | c => 2 | d => 0 | e => 4 | f => 5

theorem check50372 : Represents t50372 fromB false := by intro q v; cases q <;> cases v <;> rfl
theorem check87254 : Represents t87254 fromD true := by intro q v; cases q <;> cases v <;> rfl
theorem check167198 : Represents t167198 standard false := by intro q v; cases q <;> cases v <;> rfl

variable {table : Table} {code : Q → ℕ} {mirror : Bool}

theorem Represents.simulates (rep : Represents table code mirror) (s : C) :
    advance table (encode code mirror s) = encode code mirror (step s) := by
  have head : (encode code mirror s).2 0 = read s.r := by cases mirror <;> rfl
  rw [advance, head, show (encode code mirror s).1 = code s.q from rfl, rep, operational]
  cases table167198 s.q (read s.r) with
  | stop => rfl
  | L v p =>
    change (code p, shift (fun z => site s (index mirror z)) v (index mirror (-1))) =
      (code p, fun i => site (left p v s.l s.r) (index mirror i))
    rw [shift_left, flip_shift]
  | R v p =>
    change (code p, shift (fun z => site s (index mirror z)) v (index mirror 1)) =
      (code p, fun i => site (right p v s.l s.r) (index mirror i))
    rw [shift_right, flip_shift]

theorem Represents.orbit (rep : Represents table code mirror) {q : Q} (init : code q = 0)
    (n : ℕ) : run table n = encode code mirror (walk n (blank q)) := by
  induction n with
  | zero =>
    change ((0,fun _ => false) : Config) = (code q, fun i => site (blank q) (index mirror i))
    rw [init]
    have zero (n : ℕ) : bit n [] = false := by
      induction n with
      | zero => rfl
      | succ _ ih => exact ih
    congr 1
    funext i
    cases index mirror i <;> exact (zero _).symm
  | succ n ih =>
    rw [show run table (n+1) = advance table (run table n) from
      Function.iterate_succ_apply' _ _ _, ih, rep.simulates, walkAdd]
    rfl

/-- Change state names and orient the tape about the head, not a tape edge. -/
def normalize (perm : List ℕ) (mirror : Bool) (s : Config) : Config :=
  (perm.getD s.1 s.1, fun z => s.2 (index mirror z))

theorem normalizeB (s : C) : normalize [1,2,0,3,4,5] false (encode fromB false s) =
    encode standard false s := by cases s with | mk q l r => cases q <;> rfl

theorem normalizeD (s : C) : normalize [3,1,2,0,4,5] true (encode fromD true s) =
    encode standard false s := by
  have inv : ∀ i, index true (index true i) = i := by simp [index]
  simp only [normalize, encode, inv]
  cases s with | mk q l r => cases q <;> rfl

private theorem same_tape {s t : C} (h : encode standard false s = encode standard false t) :
    EqualTape s t := by
  have inj : Function.Injective standard := by
    intro q r e
    cases q <;> cases r <;> first | rfl | cases e
  exact ⟨inj (congrArg Prod.fst h), fun n => congrArg (fun a => a.2 (.negSucc n)) h,
    fun n => congrArg (fun a => a.2 (.ofNat n)) h⟩

theorem separate_tables (i j : ℕ) :
    normalize [1,2,0,3,4,5] false (run t50372 i) ≠ normalize [3,1,2,0,4,5] true (run t87254 j) ∧
    normalize [1,2,0,3,4,5] false (run t50372 i) ≠ run t167198 j ∧
    normalize [3,1,2,0,4,5] true (run t87254 i) ≠ run t167198 j := by
  rw [check50372.orbit (q := b) rfl, check87254.orbit (q := d) rfl j,
    check87254.orbit (q := d) rfl i, check167198.orbit (q := a) rfl,
    normalizeB, normalizeD, normalizeD]
  obtain ⟨x,y,z⟩ := noncoalescence i j
  exact ⟨fun e => x (same_tape e), fun e => y (same_tape e), fun e => z (same_tape e)⟩

end BMO.Tape
