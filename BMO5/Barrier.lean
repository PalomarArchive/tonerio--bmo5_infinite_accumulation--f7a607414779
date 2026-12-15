module

public import BMO5.Universal

@[expose] public section

set_option genInjectivity false

namespace BMO.Chart
open Grid Word

def Closed (S : Nat → Prop) := ∀ x, S x → ∃ y, Edge x y ∧ S y

def Interior (a b k v : Nat) := 0<v ∧ v+2≤A k ∧
    a*A k < b*v ∧ b*v < (a+1)*A k

/-- Uniformity is only required on open cells. Isolated boundary points
    and finitely many exceptional levels may be treated arbitrarily. -/
def Charted (S : Nat → Prop) (M b N : Nat) := ∀ k j v w a,
    N≤k → N≤j → Cong M j k → Cong M (A j) (A k) → Cong M w v →
    Interior a b k v → Interior a b j w → S (H k+v) → S (H j+w)

theorem respects {S : Nat → Prop} (c : Closed S) {x y t : Nat} (h : S x) (p : Run t x y) : S y := by
  induction p with
  | root => exact h
  | more _ e ih =>
    obtain ⟨_,q,r⟩ := c _ (ih h)
    rw [deterministic e q];exact r

theorem evade {S : Nat → Prop} (c : Closed S) {x j t : Nat} (p : Run t x (H j)) : ¬ S x := by
  intro a
  obtain ⟨y,e,_⟩ := c _ (respects c a p)
  exact stop j y e

theorem far {S : Nat → Prop} {x : Nat} (c : Closed S) (p : S x) (n : Nat) : ∃ y, S y ∧ n≤y := by
  induction n with
  | zero => exact ⟨_,p,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨z,u,v⟩ := ih
    obtain ⟨y,e,w⟩ := c _ u
    exact ⟨y,w,by nb [v,grows e]⟩

theorem grid (x D n : Nat) (h : x < n*D) : ∃ a, a<n ∧ a*D≤x ∧ x<(a+1)*D := by
  induction n with
  | zero => rw [Nat.zero_mul] at h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases Nat.lt_or_ge x (n*D) with
    | inr e => exact ⟨n,by nb [],e,h⟩
    | inl e => obtain ⟨a,u,v⟩ := ih e;exact ⟨a,by nb [u],v⟩

theorem boundary {S : Nat → Prop} {M b N i p k v : Nat}
    (c : Closed S) (s : Charted S M b N) (m : 1≤M) (d : 1≤b)
    (u : 1≤p) (t : ∀ z, i≤z → Cong M (A (z+p)) (A z)) (l : i≤k) (g : N≤k)
    (low : 0<v) (high : v+2≤A k) (h : S (H k+v)) : ∃ a, b*v=a*A k := by
  have r : b*v < b*A k := by nb [mulL b high,mulL 2 d]
  obtain ⟨a,w,x,y⟩ := grid _ _ _ r
  cases Nat.lt_or_ge (a*A k) (b*v) with
  | inr z => exact ⟨a,Nat.le_antisymm z x⟩
  | inl z =>
    obtain ⟨word,j,q,up,_,f⟩ := allCells (M*p) a b k v k (posProduct m u) w
    have t0 := f 0
    rw [Nat.mul_zero,Nat.add_zero] at t0
    obtain ⟨e,r,e',b0,b1,w0,w1,path⟩ := t0
    have ac : Cong M (A j) (A k) := by
      obtain ⟨a0,a1⟩ := e.multiple up
      rw [a1,show k+M*p*a0=k+p*(M*a0) by nb []]
      exact phaseMultiple (fun z a => t z (Nat.le_trans l a)) _
    have sk := s k j v r a g (Nat.le_trans g up) (weaken ⟨p,rfl⟩ e) ac (weaken ⟨p,rfl⟩ e')
      ⟨low,high,z,y⟩ ⟨b0,b1,w0,w1⟩ h
    exact False.elim (evade c path sk)

theorem rowOf {x y : Nat} (e : Edge x y) : ∃ k v, x=H k+v ∧ 0<v ∧ v+2≤A k ∧ y+3=A k+3*v := by
  obtain ⟨k,r,a,i,o⟩ := e
  exact ⟨k,r+1,by nb [i,(baseH k).symm],by nb [],by nb [a],by nb [o]⟩

theorem rangeLevel {x k v : Nat} (e : x=H k+v) (l : v+2≤A k) : x<H (k+1) := by
  nb [e,l,(pitch k).symm]

theorem adjacent {x y k j v w : Nat} (a : x=H k+v) (r : y+3=A k+3*v) (l : v+2≤A k)
    (e : y=H j+w) (u : w+2≤A j) (p : Edge x y) : k≤j ∧ j≤k+2 := by
  constructor
  · cases Nat.lt_or_ge j k with
    | inr h => exact h
    | inl h =>
      have z : H (j+1) ≤ H k := monoH h
      exact False.elim (Nat.not_succ_le_zero 0 (by nb [z,rangeLevel e u,a.symm,grows p]))
  · cases Nat.lt_or_ge (k+2) j with
    | inr h => exact h
    | inl h =>
      have z : H (k+1+1+1) ≤ H j := monoH h
      have g := baseH (k+1+1+1)
      rw [twice,twice,twice] at g
      exact False.elim (Nat.not_succ_le_zero 0 (by nb [g.symm,z,e.symm,r,mulL 3 l,mulL 4 (floorA k)]))

theorem between {A x y h : Nat} (a : 0<h) (b : h<A) (e : A*x+h=A*y) : False := by
  cases Nat.lt_or_ge x y with
  | inl l => exact Nat.not_succ_le_zero 0 (by nb [mulL A (Nat.succ_le_of_lt l),e.symm,b])
  | inr l => exact Nat.not_succ_le_zero 0 (by nb [mulL A l,e,a])

theorem noTwo {k j b v w : Nat} (p : 1≤b) (l : k≤j) (h : b*(j+2)<A k)
    (e : H j+w+3=A k+3*v) (a : ∃ r, b*v=r*A k) (c : ∃ s, b*w=s*A j) : False := by
  obtain ⟨r,x⟩ := a
  obtain ⟨s,y⟩ := c
  obtain ⟨i,z⟩ := Nat.le.dest l
  have AEq : A j=A k*2^i := (congrArg A z.symm).trans (scaledA k i)
  have d : 3*v+A k+(j+2)=A j+w := by nb [e.symm,baseH j]
  have pos : 0 < b*(j+2) := by nb [p]
  exact between (x:=3*r+b) (y:=2^i*(b+s)) pos h
    (by nb [mulE b d,mulE 3 x.symm,y,mulE (b+s) AEq])

/-- A finite chart with ANY fixed resolution and modulus cannot certify
    a single non-halting start by a forward-closed set. -/
theorem noChartTrap {S : Nat → Prop} {M b N : Nat} (m : 1≤M) (d : 1≤b)
    (s : Charted S M b N) (c : Closed S) : ∀ x, ¬ S x := by
  intro x h
  obtain ⟨i,p,u,t⟩ := periodA m
  obtain ⟨L,z,bk⟩ := capital last b (i+N)
  obtain ⟨y,g,r⟩ := far c h (H L)
  obtain ⟨y',e,g'⟩ := c _ g
  obtain ⟨_,f,_⟩ := c _ g'
  obtain ⟨k,v,a,l,o,w0⟩ := rowOf e
  obtain ⟨j,w,a',l',o',_⟩ := rowOf f
  have q : L≤k := by
    cases Nat.lt_or_ge k L with
    | inr b => exact b
    | inl b => exact False.elim (Nat.not_le_of_gt (rangeLevel a o) (Nat.le_trans (monoH b) r))
  obtain ⟨j0,j1⟩ := adjacent a w0 o a' o' e
  have b' := bankUp bk q
  unfold Bank at b'
  rw [den,debt] at b'
  have small : b*(j+2)<A k := by nb [mulL b j1,b']
  rw [a] at g
  rw [a'] at g' w0
  exact noTwo d j0 small w0
    (boundary c s m d u t (by nb [z,q]) (by nb [z,q]) l o g)
    (boundary c s m d u t (by nb [z,q,j0]) (by nb [z,q,j0]) l' o' g')
end BMO.Chart
