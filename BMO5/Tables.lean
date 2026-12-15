module

public import BMO5.Normal

@[expose] public section

set_option genInjectivity false

namespace BMO.Tape
open Q

/- Three literal tables. Directions are expressed in local coordinates,
   not relative to the common table. The configuration comparison is made
   after the stated state permutation and, in the third case, reflection. -/
inductive Move where | L (bit : Bool) (q : Q) | R (bit : Bool) (q : Q) | stop
open Move

def act (m : Move) (s : C) : C := match m with
  | L v p => left p v s.l s.r
  | R v p => right p v s.l s.r
  | .stop => s

def table50372 : Q → Bool → Move
  | a,false => R true b  | a,true => L false d
  | b,false => L true c  | b,true => R false a
  | c,false => R true a  | c,true => L true b
  | d,false => L true a  | d,true => L true e
  | e,false => R true f  | e,true => L false c
  | f,false => .stop     | f,true => R false e

def table167198 : Q → Bool → Move
  | a,false => R true b  | a,true => L true c
  | b,false => R true c  | b,true => L false d
  | c,false => L true a  | c,true => R false b
  | d,false => L true b  | d,true => L true e
  | e,false => R true f  | e,true => L false a
  | f,false => .stop     | f,true => R false e

def table87254 : Q → Bool → Move
  | a,false => R true b  | a,true => R true e
  | b,false => L true c  | b,true => R false a
  | c,false => R true d  | c,true => L false b
  | d,false => L true b  | d,true => R true c
  | e,false => L true f  | e,true => R false d
  | f,false => .stop     | f,true => L false e

def perm50372 : Q → Q | a => b | b => c | c => a | d => d | e => e | f => f
def perm87254 : Q → Q | a => d | b => b | c => c | d => a | e => e | f => f

def orient (p : Q → Q) (flip : Bool) : Move → Move
  | L v q => if flip then R v (p q) else L v (p q)
  | R v q => if flip then L v (p q) else R v (p q)
  | .stop => .stop

theorem operational (s : C) : step s = act (table167198 s.q (read s.r)) s := by
  cases s with
  | mk q l r =>
    cases q <;> unfold step <;> dsimp only <;> cases read r <;> rfl

theorem identify50372 (q : Q) (v : Bool) : orient perm50372 false (table50372 q v) =
    table167198 (perm50372 q) v := by cases q <;> cases v <;> rfl

theorem identify87254 (q : Q) (v : Bool) : orient perm87254 true (table87254 q v) =
    table167198 (perm87254 q) v := by cases q <;> cases v <;> rfl

theorem originalStarts (i j : Nat) :
    (¬ EqualTape (walk i (blank (perm50372 a))) (walk j (blank (perm87254 a)))) ∧
    (¬ EqualTape (walk i (blank (perm50372 a))) (walk j (blank a))) ∧
    (¬ EqualTape (walk i (blank (perm87254 a))) (walk j (blank a))) := noncoalescence i j
end BMO.Tape
