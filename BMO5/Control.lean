module

public import BMO5.Blocks

@[expose] public section

set_option genInjectivity false

namespace BMO.Chart
open Grid Word

theorem unitCycle {m p : Nat} (r : Cong m (3^p) 1) (n : Nat) : Cong m (3^(p*n)) 1 := by
  induction n with
  | zero => exact Cong.re _ _
  | succ n ih =>
    rw [Nat.mul_succ,pow3Add]
    exact ih.mul r

theorem getPeriods {m : Nat} (p : Unit3 m) :
    ∃ k i j, Cong m (3^(i+j+4)) 1 ∧ ∀ z, k≤z → Cong m (A (z+(i+2))) (A z) := by
  obtain ⟨k,d,l,h⟩ := periodA (unitPos p)
  obtain ⟨r,c⟩ := Nat.le.dest l
  obtain ⟨a,v,u⟩ := period3 p
  obtain ⟨s,f⟩ := Nat.le.dest v
  refine ⟨k,2*r,s*(2*r+4),?_,?_⟩
  · rw [show 2*r+s*(2*r+4)+4=a*(2*r+4) by nb [mulE (2*r+4) f]]
    exact unitCycle u _
  · intro z g
    rw [show z+(2*r+2)=z+d+d by nb [mulE 2 c]]
    exact (h _ (by nb [g])).trn (h z g)

theorem negMod {r m : Nat} (e : 1+r=m) (z : Nat) : Cong m (z+r*z) 0 :=
  (Cong.zeroMul m z).arr (by nb [mulE z e]) rfl

/-- Two switch positions give a modular unit: 2·9δ(k)−9δ(k+1)=27. -/
theorem twoSwitch {r m : Nat} (e : 1+r=m) (k q : Nat) :
    Cong m (driftPair r k (2*q) (9*r*q)) (27*q) := by
  refine ⟨0,9*q*delta r (k+1),?_⟩
  unfold driftPair delta
  rw [twice,← e];nb []

theorem tune {m r : Nat} (p : Unit3 m) (e : 1+r=m) (d c k a : Nat) :
    ∃ x y, x≤m ∧ y≤m ∧ Cong m (a+3^d*3^c*driftPair r k x y) 0 := by
  obtain ⟨v,h⟩ := invPow p (d+c+3)
  let q := v*(r*a)
  obtain ⟨l,u⟩ := resSpec (unitPos p) (2*q)
  obtain ⟨s,t⟩ := resSpec (unitPos p) (9*r*q)
  have b := (u.byL 9).times (delta r k)
  have g := (b.add (t.times (delta r (k+1)))).trn (twoSwitch e k q)
  have inv : Cong m (3^d*3^c*(27*q)) (r*a) := by
    rw [pow3Add (d+c),pow3Add,show 3^3=27 by rfl] at h
    exact (h.times (r*a)).arr (by unfold q;nb []) (by nb [])
  exact ⟨_,_,Nat.le_of_lt l,Nat.le_of_lt s,
    ((Cong.re m a).add ((g.byL (3^d*3^c)).trn inv)).trn (negMod e a)⟩

theorem offRoot {m r k u : Nat} {w : Word} (e : 1+r=m)
    (d : Cong m (off r k w+den w*u) 0) : Root w k u m := by
  obtain ⟨i,j,h⟩ := d
  unfold off at h
  exact ⟨j,i+A k*top w,by nb [h.symm,mulE (A k*top w) e]⟩

/-- Force an arbitrary initial residue while retaining a perfect tail. -/
theorem force {m k i j : Nat} (p : Unit3 m) (u : Cong m (3^(i+j+4)) 1)
    (aPeriod : ∀ z, k≤z → Cong m (A (z+(i+2))) (A z)) (h v : Nat) :
    ∃ w, Perfect w k (3^h) ∧ Root w k v m := by
  obtain ⟨r,e⟩ := Nat.le.dest (unitPos p)
  obtain ⟨a,d,H⟩ := reservoir r h m i j k m u aPeriod
  obtain ⟨x,y,l,g,f⟩ := tune p e d (i+j) k (a+3^d*v)
  obtain ⟨w,b,c,s⟩ := H _ _ l g
  exact ⟨w,b,offRoot e ((s.add (c.times v)).trn (f.arr (by nb []) rfl))⟩

/-- A cofactor and a power of three are controlled simultaneously. -/
theorem baseControl {m : Nat} (p : Unit3 m) (h : Nat) : ∃ start, ∀ k v, start≤k →
    ∃ w, Root w k v (3^h*m) := by
  obtain ⟨start,i,j,u,q⟩ := getPeriods p
  refine ⟨start,?_⟩
  intro k v b
  obtain ⟨w,y,z⟩ := force p u (k:=k) (fun i a => q i (Nat.le_trans b a)) h v
  exact ⟨w,crt p z (y v)⟩

theorem enterZero {m k v : Nat} {w : Word} (p : Root w k (3*v+k+2) m) :
    Root (stay w) k v m := by
  obtain ⟨i,j,e⟩ := p
  refine ⟨i,j,?_⟩
  rw [top,den,debt];nb [e]

theorem enterOne {m r k v : Nat} {w : Word} (a : 1+r=m)
    (p : Root w (k+1) (3*v+k+3+r*A k) m) : Root (rise w) k v m := by
  obtain ⟨i,j,e⟩ := p
  rw [twice] at e
  refine ⟨i,j+den w*A k,?_⟩
  rw [top,den,debt];nb [e,mulE (den w*A k) a]
end BMO.Chart
