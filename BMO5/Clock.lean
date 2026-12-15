module

public import BMO5.Sweeps

@[expose] public section

set_option genInjectivity false

namespace BMO.Tape
open Grid Q

theorem shuttle (i j m s : Nat) : Pass (4*s*(s+j+1))
    (Z (i+s) j (m+2*s)) (Z i (j+2*s) m) := by
  induction s generalizing j with
  | zero => rw [Nat.mul_zero,Nat.zero_mul];exact refl _
  | succ s ih =>
    have h := cat (zig (i+s) j (m+2*s)) (ih (j+2))
    rw [show m+2*s+2=m+2*(s+1) by nb [],show j+2+2*s=j+2*(s+1) by nb []] at h
    exact clock (by nb []) h

theorem drain (j s : Nat) : Pass (4*s*s+4*s*j+14*s+4*j+15)
    (Y j (2*s+1)) (X 1 (2*j+4*s+6)) := by
  induction s generalizing j with
  | zero => exact clock (by nb []) (unpack j)
  | succ s ih =>
    have h := cat (slide j (2*s+1)) (ih (j+2))
    rw [show 2*s+1+2=2*(s+1)+1 by nb [],show 2*(j+2)+4*s+6=2*j+4*(s+1)+6 by nb []] at h
    exact clock (by nb []) h

def toll (k : Nat) := 4*k*k+22*k+25
def price (k r : Nat) := 12*r*r+8*k*r+18*r

theorem double (k m : Nat) : Pass (toll (k+1))
    (step (X (k+1) (m+2*k+8))) (X (2*k+6) m) := by
  have p := shuttle 0 0 (m+4) (k+1)
  rw [Nat.zero_add,Nat.zero_add] at p
  have a := cat (enter k (m+4+2*(k+1))) (cat p (refill (2*(k+1)) m))
  rw [show m+4+2*(k+1)+2=m+2*k+8 by nb [],show 2*(k+1)+4=2*k+6 by nb []] at a
  exact clock (by unfold toll;nb []) a

theorem closeA (k i a : Nat) (h : k+1=a+i) : Pass (price (k+1) (i+1))
    (step (X (k+1) (2*(i+1)))) (X 1 (2*((k+1)+3*(i+1)+1))) := by
  have p := enter k (2*i)
  rw [h,show 2*i+2=2*(i+1) by nb []] at p
  have q := shuttle a 0 0 i
  rw [Nat.zero_add] at q
  have r := cat p (cat q (cat (residualZero a (2*i)) (drain (a+1) (2*i))))
  rw [h,show 2*(a+i+3*(i+1)+1)=2*(a+1)+4*(2*i)+6 by nb []]
  exact clock (by unfold price;nb [mulE 2 h]) r

theorem closeB (k : Nat) : Pass (price (k+1) (k+3))
    (step (X (k+1) (2*(k+3)))) (X 1 (2*((k+1)+3*(k+3)+1))) := by
  have p := enter k (2+2*(k+1))
  have q := shuttle 0 0 2 (k+1)
  rw [Nat.zero_add,Nat.zero_add] at q
  have r := residualTwo (2*(k+1))
  rw [show 2*(2*(k+1))+5=2*(2*(k+1)+2)+1 by nb []] at r
  have s := cat p (cat q (cat r (drain 0 (2*(k+1)+2))))
  rw [show 2+2*(k+1)+2=2*(k+3) by nb [],show 2*0+4*(2*(k+1)+2)+6=2*((k+1)+3*(k+3)+1) by nb []] at s
  exact clock (by unfold price;nb []) s

theorem finish (k i : Nat) (b : i ≤ k+2) : Pass (price (k+1) (i+1))
    (step (X (k+1) (2*(i+1)))) (X 1 (2*((k+1)+3*(i+1)+1))) := by
  cases Nat.lt_or_ge (k+1) i with
  | inl l =>
    have e : i=k+2 := Nat.le_antisymm b l
    rw [e];exact closeB k
  | inr l =>
    obtain ⟨a,h⟩ := Nat.le.dest l
    exact closeA k i a (by nb [h.symm])

def K (j : Nat) := A j-4

theorem identityK (j : Nat) : K j+4=A j := subAdd (by nb [floorA j])
theorem ruler (j : Nat) : K (j+1) = 2*K j+4 := by
  have h := identityK (j+1)
  rw [twice] at h
  nb [h,mulE 2 (identityK j).symm]

theorem hasK (j : Nat) : ∃ k, K j=k+1 := by
  have h : 1 ≤ K j := by nb [floorA j,(identityK j).symm]
  obtain ⟨k,e⟩ := Nat.le.dest h
  exact ⟨k,by nb [e.symm]⟩

def Mark (x : Nat) := X 1 (2*x)
def clockSum : Nat → Nat | 0 => 0 | j+1 => clockSum j+toll (K j)+1

theorem unflag (k m : Nat) : flag (X (k+2) m)=false := by
  change flag ⟨d,[],I (O (I (O (T k (U m [])))))⟩=false
  cases T k (U m []) <;> rfl

theorem marked {x : Nat} (h : 0<x) : flag (Mark x)=true := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  change 1+k=x at e
  rw [← e,Mark,show 2*(1+k)=2*k+2 by nb []];rfl

theorem ladder (j r : Nat) : Pass (clockSum j)
    (step (Mark (H j+r))) (step (X (K j) (2*r))) := by
  induction j generalizing r with
  | zero => rw [show H 0=0 by rfl,Nat.zero_add];exact refl _
  | succ j ih =>
    obtain ⟨k,h⟩ := hasK j
    have a := ih (r+k+4)
    have b : H j+(r+k+4)=H (j+1)+r := by nb [(pitch j).symm,identityK j,h.symm]
    rw [h,b,show 2*(r+k+4)=2*r+2*k+8 by nb []] at a
    have c := cat a (double k (2*r))
    have p := cons (unflag (2*k+4) (2*r)) (refl (step (X (2*k+6) (2*r))))
    rw [clockSum,ruler,h,show 2*(k+1)+4=2*k+6 by nb []]
    exact cat c p

/-- The observed successor is exactly the arithmetic return, with no
    other observed configuration in between. The initial step is separate. -/
theorem jump {k r x y : Nat} (e : Slice k r x y) :
    Pass (clockSum k+price (K k) (r+1)) (step (Mark x)) (Mark y) := by
  obtain ⟨lim,i,o⟩ := e
  obtain ⟨j,h⟩ := hasK k
  have a := ladder k (r+1)
  have b : H k+(r+1)=x := by nb [baseH k,i.symm]
  have d := identityK k
  rw [h] at d
  rw [b,h] at a
  have c := cat a (finish j r (by nb [lim,d.symm]))
  have yv : y=j+1+3*(r+1)+1 := by nb [o,d.symm]
  rw [h,yv];exact c

theorem fatal (j : Nat) : Pass (clockSum j+2*K j+1)
    (step (Mark (H j))) (Fin (K j)) := by
  obtain ⟨k,h⟩ := hasK j
  have p := ladder j 0
  rw [h,Nat.add_zero] at p
  rw [h]
  exact clock (by nb []) (cat p (exhaust k))
end BMO.Tape
