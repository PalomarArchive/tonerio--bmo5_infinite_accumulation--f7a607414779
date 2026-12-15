module

public import BMO5.ChartJoint
public import BMO5.Capacity

@[expose] public section

set_option genInjectivity false

namespace BMO.Chart
open Grid
namespace Cong
variable {m x y z a b : Nat}

theorem re (m x : Nat) : Cong m x x := ⟨0,0,rfl⟩
theorem ofEq (e : x=y) : Cong m x y := by rw [e];exact re _ _
theorem sy (h : Cong m x y) : Cong m y x := by
  obtain ⟨i,j,e⟩ := h;exact ⟨j,i,e.symm⟩
theorem trn (h : Cong m x y) (g : Cong m y z) : Cong m x z := by
  obtain ⟨i,j,e⟩ := h;obtain ⟨u,v,r⟩ := g;exact ⟨i+u,j+v,by nb [e,r]⟩
theorem add (h : Cong m x y) (g : Cong m a b) : Cong m (x+a) (y+b) := by
  obtain ⟨i,j,e⟩ := h;obtain ⟨u,v,r⟩ := g;exact ⟨i+u,j+v,by nb [e,r]⟩
theorem plus (h : Cong m x y) (a : Nat) : Cong m (x+a) (y+a) := h.add (re _ _)
theorem mul (h : Cong m x y) (g : Cong m a b) : Cong m (x*a) (y*b) := by
  obtain ⟨i,j,e⟩ := h;obtain ⟨u,v,r⟩ := g
  exact ⟨i*a+u*y,j*a+v*y,by nb [mulE a e,mulE y r]⟩
theorem times (h : Cong m x y) (a : Nat) : Cong m (x*a) (y*a) := h.mul (re _ _)
theorem byL (h : Cong m x y) (a : Nat) : Cong m (a*x) (a*y) := (re _ _).mul h
theorem power (h : Cong m x y) (n : Nat) : Cong m (x^n) (y^n) := by
  induction n with
  | zero => exact re _ _
  | succ n ih => rw [Nat.pow_succ,Nat.pow_succ];exact ih.mul h
theorem arr (h : Cong m x y) (l : a=x) (r : y=b) : Cong m a b := by rw [l,← r];exact h
theorem cancelPlus (h : Cong m (x+a) (y+a)) : Cong m x y := by
  obtain ⟨i,j,e⟩ := h;exact ⟨i,j,by nb [e]⟩
theorem zeroMul (m x : Nat) : Cong m (m*x) 0 := ⟨0,x,by nb []⟩
theorem multiple (h : Cong m x y) (l : y≤x) : ∃ z, x=y+m*z := by
  obtain ⟨i,j,e⟩ := h
  cases Nat.lt_or_ge j i with
  | inl a =>
    have g := Nat.le_of_lt a
    have u : x≤y := by nb [e,mulL m g]
    exact ⟨0,by rw [Nat.le_antisymm u l];rfl⟩
  | inr a =>
    obtain ⟨k,u⟩ := Nat.le.dest a
    exact ⟨k,by nb [e,mulE m u.symm]⟩
end Cong

theorem unitPos {m : Nat} (h : Unit3 m) : 1≤m := by
  obtain ⟨_,p|p⟩ := h <;> nb [p.symm]

theorem inv3 {m : Nat} (h : Unit3 m) : ∃ v, Cong m (3*v) 1 := by
  obtain ⟨r,p|p⟩ := h
  · exact ⟨2*r+1,0,2,by nb [mulE 2 p.symm]⟩
  · exact ⟨r+1,0,1,by nb [p.symm]⟩

theorem invPow {m : Nat} (h : Unit3 m) (t : Nat) : ∃ v, Cong m (3^t*v) 1 := by
  induction t with
  | zero => exact ⟨1,Cong.re _ _⟩
  | succ t ih =>
    obtain ⟨v,e⟩ := ih
    obtain ⟨u,f⟩ := inv3 h
    exact ⟨v*u,(e.mul f).arr (by rw [Nat.pow_succ];nb []) rfl⟩

theorem erasePow {m x y : Nat} (h : Unit3 m) (t : Nat)
    (p : Cong m (3^t*x) (3^t*y)) : Cong m x y := by
  obtain ⟨v,a⟩ := invPow h t
  have l : Cong m x (v*(3^t*x)) := (a.sy.times x).arr (by nb []) (by nb [])
  have r : Cong m (v*(3^t*y)) y := (a.times y).arr (by nb []) (by nb [])
  exact (l.trn (p.byL v)).trn r

theorem crt {m t x y : Nat} (h : Unit3 m) (p : Cong m x y) (q : Cong (3^t) x y) :
    Cong (3^t*m) x y := by
  obtain ⟨i,j,e⟩ := q
  have z : Cong m (3^t*i) (3^t*j) := by
    apply Cong.cancelPlus (a:=x)
    exact (p.sy.add (Cong.re m (3^t*j))).arr (by nb [e]) (by nb [])
  obtain ⟨a,b,f⟩ := erasePow h t z
  exact ⟨b,a,by nb [e,mulE (3^t) f.symm]⟩

theorem factorAux (x n : Nat) (lo : 1≤x) (hi : x≤n) : ∃ h m, x=3^h*m ∧ Unit3 m := by
  induction n generalizing x with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans lo hi))
  | succ n ih =>
    have z := divSpec x
    cases u : tr x <;> rw [u] at z
    · change x=3*third x+0 at z
      have p : 1 ≤ third x := Nat.le_of_mul_le_mul_left (c:=3)
        (by cases Nat.lt_or_ge 0 (third x) with
            | inl l => exact mulL _ l
            | inr r => exact False.elim (Nat.not_succ_le_zero 0 (by nb [lo,z,mulL 3 r]))) (by decide)
      obtain ⟨h,m,e,q⟩ := ih (third x) p (by nb [z.symm,hi,p])
      exact ⟨h+1,m,by rw [Nat.pow_succ];nb [z,mulE 3 e],q⟩
    · exact ⟨0,x,by rw [Nat.pow_zero,Nat.one_mul],third x,.inl z⟩
    · exact ⟨0,x,by rw [Nat.pow_zero,Nat.one_mul],third x,.inr z⟩

theorem factor (x : Nat) (h : 1≤x) : ∃ a m, x=3^a*m ∧ Unit3 m := factorAux x x h (Nat.le_refl _)

def res (m : Nat) : Nat → Nat
  | 0 => 0
  | x+1 => if res m x+1<m then res m x+1 else 0

theorem resSpec {m : Nat} (p : 1≤m) (x : Nat) : res m x<m ∧ Cong m (res m x) x := by
  induction x with
  | zero => exact ⟨p,Cong.re _ _⟩
  | succ x ih =>
    rw [res]
    cases Nat.lt_or_ge (res m x+1) m with
    | inl g => rw [ite_eq_left g];exact ⟨g,ih.2.plus 1⟩
    | inr g =>
      rw [ite_eq_right (Nat.not_lt_of_ge g)]
      have e := Nat.le_antisymm (Nat.succ_le_of_lt ih.1) g
      exact ⟨p,((Cong.zeroMul m 1).sy.arr rfl (by nb [e.symm])).trn (ih.2.plus 1)⟩

theorem findEq (f : Nat → Nat) (n v : Nat) :
    (∃ i, i<n ∧ f i=v) ∨ (∀ i, i<n → f i≠v) := by
  induction n with
  | zero => exact .inr (fun _ l => False.elim (Nat.not_lt_zero _ l))
  | succ n ih =>
    cases Nat.decEq (f n) v with
    | isTrue h => exact .inl ⟨n,by nb [],h⟩
    | isFalse h =>
      cases ih with
      | inl p => obtain ⟨i,a,b⟩ := p; exact .inl ⟨i,by nb [a],b⟩
      | inr p =>
        right;intro i l
        cases Nat.lt_or_ge i n with
        | inl r => exact p i r
        | inr r => rw [Nat.le_antisymm (Nat.le_of_succ_le_succ l) r]; exact h

theorem splitPair (f : Nat → Nat) (n : Nat) :
    (∃ i j, i<j ∧ j<n ∧ f i=f j) ∨ (∀ i j, i<n → j<n → f i=f j → i=j) := by
  induction n with
  | zero => exact .inr (fun _ _ h => False.elim (Nat.not_lt_zero _ h))
  | succ n ih =>
    cases ih with
    | inl p => obtain ⟨i,j,a,b,c⟩ := p;exact .inl ⟨i,j,a,by nb [b],c⟩
    | inr distinct =>
      cases findEq f n (f n) with
      | inl p => obtain ⟨i,a,e⟩ := p;exact .inl ⟨i,n,a,by nb [],e⟩
      | inr h =>
        right;intro i j a b e
        cases Nat.lt_or_ge i n with
        | inl l =>
          cases Nat.lt_or_ge j n with
          | inl r => exact distinct i j l r e
          | inr r => rw [Nat.le_antisymm (Nat.le_of_succ_le_succ b) r] at e;exact False.elim (h i l e)
        | inr l =>
          have p := Nat.le_antisymm (Nat.le_of_succ_le_succ a) l
          cases Nat.lt_or_ge j n with
          | inl r => rw [p] at e;exact False.elim (h j r e.symm)
          | inr r => exact p.trans (Nat.le_antisymm (Nat.le_of_succ_le_succ b) r).symm

theorem repeatAt {m : Nat} (h : 1≤m) (f : Nat → Nat) : ∃ i r, 1≤r ∧ Cong m (f (i+r)) (f i) := by
  let g := fun i => res m (f i)
  cases splitPair g (m+1) with
  | inl p =>
    obtain ⟨i,j,l,_,e⟩ := p
    obtain ⟨r,a⟩ := Nat.le.dest (Nat.le_of_lt l)
    have c := (resSpec h (f j)).2.sy.trn ((Cong.ofEq e.symm).trn (resSpec h (f i)).2)
    exact ⟨i,r,by nb [l,a.symm],by rw [a];exact c⟩
  | inr p =>
    have t := injectCount (m+1) m (fun i j => g i=j)
      (fun i _ => ⟨_,(resSpec h (f i)).1,rfl⟩)
      (fun i j _ a b x y => p i j a b (x.trans y.symm))
    exact False.elim (Nat.lt_irrefl m t)

theorem pow3Add (x y : Nat) : 3^(x+y)=3^x*3^y := by
  induction y with
  | zero => rw [Nat.add_zero,Nat.pow_zero,Nat.mul_one]
  | succ y ih => rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ 3 y];nb []

theorem period3 {m : Nat} (h : Unit3 m) : ∃ r, 1≤r ∧ Cong m (3^r) 1 := by
  obtain ⟨i,r,l,p⟩ := repeatAt (unitPos h) (fun k => 3^k)
  change Cong m (3^(i+r)) (3^i) at p
  rw [pow3Add] at p
  exact ⟨r,l,erasePow h i (p.arr rfl (by nb []))⟩

theorem periodA {m : Nat} (h : 1≤m) : ∃ i r, 1≤r ∧ ∀ k, i≤k → Cong m (A (k+r)) (A k) := by
  obtain ⟨i,r,l,p⟩ := repeatAt h A
  refine ⟨i,r,l,?_⟩
  intro k b
  obtain ⟨w,e⟩ := Nat.le.dest b
  rw [← e,show i+w+r=i+r+w by nb [],scaledA (i+r),scaledA i w]
  exact p.times _
end BMO.Chart
