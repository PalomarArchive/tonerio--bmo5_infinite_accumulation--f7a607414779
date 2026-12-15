module

public import BMO5.Modular

@[expose] public section

set_option genInjectivity false

namespace BMO.Chart
open Grid Word

/- Work with the nonnegative representative r=M−1 of minus one. A pair
   of adjacent 01/10 switches changes the forward affine constant in a
   way that is independent of the rest of the word. -/
def off (r k : Nat) (w : Word) := debt w k+r*A k*top w
def delta (r k : Nat) := 3+2*r*A k
def cost0 (r k : Nat) := 4*k+9+r*A k

theorem offStay (r k : Nat) (w : Word) : off r k (stay w)=off r k w+den w*(k+2) := by
  unfold off;rw [debt,top];nb []
theorem offRise (r k : Nat) (w : Word) : off r k (rise w)=off r (k+1) w+den w*(k+3+r*A k) := by
  unfold off;rw [debt,top,twice];nb []

theorem toggle (r k x h : Nat) (u : x≤1) (w : Word) (e : Perfect w (k+1) (3^h)) :
    ∃ s, Perfect s k (3^h) ∧ den s=9*den w ∧ off r k s=off r (k+1) w+den w*(cost0 r k+x*delta r k) := by
  cases x with
  | zero =>
    refine ⟨stay (rise w),rootStay (rootRise e (threePos h)),?_,?_⟩
    · rw [den,den];nb []
    · rw [offStay,offRise,den];unfold cost0;nb []
  | succ x =>
    have a : x=0 := Nat.le_antisymm (Nat.le_of_succ_le_succ u) (Nat.zero_le _)
    subst x
    refine ⟨rise (stay w),rootRise (rootStay e) (threePos h),?_,?_⟩
    · rw [den,den];nb []
    · rw [offRise,offStay,den];unfold cost0 delta;nb []

theorem padding (r k h i j : Nat) : ∃ a, ∀ w, Perfect w (k+i) (3^h) →
    ∃ s, Perfect s k (3^h) ∧ den s=3^(i+j)*den w ∧ off r k s=off r (k+i) w+den w*a := by
  induction i generalizing k with
  | zero =>
    rw [Nat.zero_add,Nat.add_zero]
    induction j with
    | zero => exact ⟨0,fun w e => ⟨w,e,by rw [Nat.pow_zero,Nat.one_mul],rfl⟩⟩
    | succ j ih =>
      obtain ⟨a,p⟩ := ih
      refine ⟨a+3^j*(k+2),?_⟩
      intro w e
      obtain ⟨z,b,c,d⟩ := p w e
      refine ⟨stay z,rootStay b,?_,?_⟩
      · rw [den,c,Nat.pow_succ];nb []
      · rw [offStay,d,c];nb []
  | succ i ih =>
    obtain ⟨a,p⟩ := ih (k+1)
    rw [show k+i.succ=k+1+i by nb []]
    refine ⟨a+3^(i+j)*(k+3+r*A k),?_⟩
    intro w e
    obtain ⟨z,b,c,d⟩ := p w e
    refine ⟨rise z,rootRise b (threePos h),?_,?_⟩
    · rw [den,c,Nat.succ_add,Nat.pow_succ];nb []
    · rw [offRise,d,c];nb []

def driftPair (r k x y : Nat) := 9*x*delta r k + y*delta r (k+1)

theorem segment (r k h i j : Nat) : ∃ a, ∀ w, Perfect w (k+(i+2)) (3^h) →
    ∀ x y, x≤1 → y≤1 → ∃ s, Perfect s k (3^h) ∧ den s=3^(i+j+4)*den w ∧
      off r k s=off r (k+(i+2)) w+den w*(a+3^(i+j)*driftPair r k x y) := by
  obtain ⟨a,p⟩ := padding r (k+1+1) h i j
  rw [show k+(i+2)=k+1+1+i by nb []]
  refine ⟨a+3^(i+j)*(9*cost0 r k+cost0 r (k+1)),?_⟩
  intro w b x y l u
  obtain ⟨z,f,g,e⟩ := p w b
  obtain ⟨q,f',g',e'⟩ := toggle r (k+1) y h u z f
  obtain ⟨s,f'',g'',e''⟩ := toggle r k x h l q f'
  refine ⟨s,f'',?_,?_⟩
  · rw [g'',g',g,pow3Add (i+j) 4,show 3^4=81 by rfl];nb []
  · rw [e'',e',e,g',g];unfold driftPair;nb []

theorem chooseBit {x n : Nat} (l : x≤n+1) : ∃ a b, a≤n ∧ b≤1 ∧ x=a+b := by
  cases Nat.lt_or_ge n x with
  | inl e => exact ⟨n,1,Nat.le_refl _,Nat.le_refl _,Nat.le_antisymm l e⟩
  | inr e => exact ⟨x,0,e,Nat.zero_le _,rfl⟩

theorem deltaRepeat {m r j k : Nat} (e : Cong m (A j) (A k)) : Cong m (delta r j) (delta r k) :=
  (Cong.re _ _).add (e.byL _)

theorem pairRepeat {m k i : Nat} (p : ∀ z, k≤z → Cong m (A (z+i)) (A z)) (r x y : Nat) :
    Cong m (driftPair r (k+i) x y) (driftPair r k x y) := by
  have a := deltaRepeat (r:=r) (p k (Nat.le_refl _))
  have b := deltaRepeat (r:=r) (p (k+1) (by nb []))
  rw [show k+1+i=k+i+1 by nb []] at b
  exact (a.byL (9*x)).add (b.byL y)

theorem reservoir (r h m i j k n : Nat)
    (u : Cong m (3^(i+j+4)) 1) (p : ∀ z, k≤z → Cong m (A (z+(i+2))) (A z)) :
    ∃ a d, ∀ x y, x≤n → y≤n → ∃ w, Perfect w k (3^h) ∧ Cong m (den w) (3^d) ∧
      Cong m (off r k w) (a+3^d*3^(i+j)*driftPair r k x y) := by
  induction n generalizing k with
  | zero =>
    obtain ⟨w,e⟩ := tailExists k h
    refine ⟨off r k w,len w,?_⟩
    intro x y l g
    refine ⟨w,e,Cong.ofEq (digits w).1,Cong.ofEq ?_⟩
    rw [Nat.le_antisymm l (Nat.zero_le _),Nat.le_antisymm g (Nat.zero_le _)]
    unfold driftPair;nb []
  | succ n ih =>
    let k' := k+(i+2)
    have l : k ≤ k' := Nat.le_add_right _ _
    obtain ⟨a,d,t⟩ := ih k' (fun z v => p z (Nat.le_trans l v))
    obtain ⟨b,prepend⟩ := segment r k h i j
    refine ⟨a+3^d*b,d,?_⟩
    intro x y s v
    obtain ⟨x',x0,bx,cx,ex⟩ := chooseBit s
    obtain ⟨y',y0,by',cy,ey⟩ := chooseBit v
    obtain ⟨w,g,e,f⟩ := t _ _ bx by'
    obtain ⟨z,g',e',f'⟩ := prepend _ g _ _ cx cy
    refine ⟨z,g',?_,?_⟩
    · exact (u.mul e).arr e' (by nb [])
    · have a0 := (pairRepeat p r x' y').byL (3^d*3^(i+j))
      have f0 := f.trn ((Cong.re m a).add a0)
      have comb := f0.add (e.times (b+3^(i+j)*driftPair r k x0 y0))
      exact comb.arr f' (by rw [ex,ey];unfold driftPair;nb [])
end BMO.Chart
