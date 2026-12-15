module

public import BMO5.Control

@[expose] public section

set_option genInjectivity false

namespace BMO.Chart
open Grid Word

theorem phaseMultiple {m k p : Nat} (h : ∀ z, k≤z → Cong m (A (z+p)) (A z)) (n : Nat) :
    Cong m (A (k+p*n)) (A k) := by
  induction n with
  | zero => exact Cong.re _ _
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc];exact (h _ (by nb [])).trn ih

theorem powerEven (n : Nat) : ∃ a, 2^(2*n)=1+3*a := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨a,h⟩ := ih
    exact ⟨1+4*a,by rw [Nat.mul_succ,powerAdd,h,show 2^2=4 by rfl];nb []⟩

theorem gearAny {m h s k : Nat} (u : Unit3 m) (p : Cong m (A (k+3^h*m*(2*s))) (A k)) :
    Gear k (3^h*m) (2*s) := by
  constructor
  · rw [show 3^h*m*(2*s)=2*(3^h*m*s) by nb []];exact powerEven _
  · obtain ⟨v,e⟩ := strideA h k (m*s)
    have c : Cong (3^(h+1)) (A (k+3^h*m*(2*s))) (A k) := by
      rw [Nat.pow_succ, show k+3^h*m*(2*s)=k+P h*(m*s) by unfold P; nb []]
      exact ⟨0,v,by nb [e]⟩
    obtain ⟨d,r⟩ := (crt u p c).multiple (monoA (Nat.le_add_right _ _))
    rw [Nat.pow_succ] at r
    exact ⟨d,by nb [r]⟩

theorem posProduct {x y : Nat} (a : 1≤x) (b : 1≤y) : 1≤x*y := Nat.mul_le_mul a b

def Control (M i : Nat) := ∀ k v, i≤k → ∃ w, Root w k v M

/-- Enlarge the input modulus only by an extra ternary factor to absorb
    the ternary part of the eventual period of A modulo the cofactor. -/
theorem prepare (M : Nat) (l : 1≤M) : ∃ D B i, (∃ s, D=M*s) ∧ 1≤D ∧ Unit3 B ∧
    Control D i ∧ ∀ k, i≤k → Gear k D B := by
  obtain ⟨a,m,f,u⟩ := factor M l
  obtain ⟨i,p,e,g⟩ := periodA (unitPos u)
  obtain ⟨b,s,z,t⟩ := factor p e
  obtain ⟨r,y⟩ := baseControl u (a+b)
  have q : Unit3 (2*s) := by
    obtain ⟨w,h|h⟩ := t
    · exact ⟨2*w,.inr (by nb [mulE 2 h])⟩
    · exact ⟨2*w+1,.inl (by nb [mulE 2 h])⟩
  refine ⟨3^(a+b)*m,2*s,i+r,⟨3^b,by rw [pow3Add];nb [mulE (3^b) f.symm]⟩,
    posProduct (threePos _) (unitPos u),q,fun k v h => y k v (by nb [h]),?_⟩
  intro k h
  apply gearAny u
  have c : 3^(a+b)*m*(2*s)=p*(2*m*3^a) := by
    rw [pow3Add];nb [mulE (2*m*3^a) z.symm]
  rw [c]
  exact phaseMultiple (fun j e => g j (by nb [h,e])) _

theorem steerControl {M cut : Nat} (p : 1≤M) (h : Control M cut) (n x y k v : Nat)
    (l : x≤y) (g : cut≤k) : ∃ w, Root w k v M ∧
    3^n*top w*y ≤ 3^n*den w*x+den w*y*2^n ∧
    3^n*den w*x ≤ 3^n*top w*y+den w*y*2^n := by
  induction n generalizing x y k v with
  | zero =>
    obtain ⟨w,q⟩ := h k v g
    refine ⟨w,q,?_,?_⟩
    · rw [Nat.pow_zero];nb [mulL y (Nat.le_of_lt (digits w).2.2.2)]
    · rw [Nat.pow_zero];nb [mulL (den w) l]
  | succ n ih =>
    cases Nat.lt_or_ge y (3*x) with
    | inr s =>
      obtain ⟨w,q,b,c⟩ := ih (3*x) y k (3*v+k+2) s g
      refine ⟨stay w,enterZero q,?_,?_⟩
      · rw [den,top,Nat.pow_succ,Nat.pow_succ];nb [mulL 3 b]
      · rw [den,top,Nat.pow_succ,Nat.pow_succ];nb [mulL 3 c]
    | inl s =>
      obtain ⟨r,e⟩ := Nat.le.dest (Nat.le_of_lt s)
      obtain ⟨z,f⟩ := Nat.le.dest p
      obtain ⟨w,q,b,c⟩ := ih r (2*y) (k+1) (3*v+k+3+z*A k) (by nb [e,mulL 3 l]) (by nb [g])
      refine ⟨rise w,enterOne f q,?_,?_⟩
      · rw [den,top,Nat.pow_succ,Nat.pow_succ];nb [mulL 3 b,mulE (3*3^n) (mulE (den w) e)]
      · rw [den,top,Nat.pow_succ,Nat.pow_succ];nb [mulL 3 c,mulE (3*3^n) (mulE (den w) e.symm)]

theorem cellControl {M cut : Nat} (p : 1≤M) (h : Control M cut)
    {a b k : Nat} (l : a<b) (g : cut≤k) (v : Nat) :
    ∃ w, Root w k v M ∧ a*den w < b*top w ∧ b*top w < (a+1)*den w := by
  let n := 4*b+4
  have f : 2*b*2^n+1 ≤ 3^n := by
    have o : 1≤2^n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) Nat.lt_two_pow_self
    have r : n=4*b+4 := rfl
    exact Nat.le_of_mul_le_mul_left (c:=2) (by nb [expands n,mulE (2^n) r.symm,mulL 2 o]) (by decide)
  obtain ⟨w,q,u,v⟩ := steerControl p h n (2*a+1) (2*b) k v (by nb [mulL 2 l]) g
  have z : 1 ≤ den w := denPos w
  refine ⟨w,q,?_,?_⟩
  · cases Nat.lt_or_ge (a*den w) (b*top w) with
    | inl r => exact r
    | inr r => exact False.elim (Nat.not_succ_le_zero 0 (by nb [mulL (2*3^n) r,v,mulL (den w) f,z]))
  · cases Nat.lt_or_ge (b*top w) ((a+1)*den w) with
    | inl r => exact r
    | inr r => exact False.elim (Nat.not_succ_le_zero 0 (by nb [mulL (2*3^n) r,u,mulL (den w) f,z]))

theorem weaken {D M x y : Nat} (s : ∃ q,D=M*q) (h : Cong D x y) : Cong M x y := by
  obtain ⟨z,e⟩ := s
  obtain ⟨i,j,p⟩ := h
  rw [e] at p
  exact ⟨z*i,z*j,by nb [p]⟩

theorem rebase {k D B u : Nat} {w : Word} (g : Gear k D B) (h : Root w k u D)
    (n : Nat) : Root w (k+D*B*n) u D := by
  obtain ⟨z,e⟩ := gearSum g n
  obtain ⟨x,y,r⟩ := h
  refine ⟨x+slope w*B*n,y+top w*3*z,?_⟩
  rw [drift];nb [mulE (top w) e,r]

/-- Every open rational grid cell with arbitrary joint k,v residues
    contains actual halting points at an entire progression of levels.
    The first level may be required to exceed any given bound. -/
theorem allCells (M a b κ u bound : Nat) (pos : 1≤M) (l : a<b) :
    ∃ w j s, bound≤j ∧ 1≤s ∧ ∀ n,
      Cong M (j+s*n) κ ∧ ∃ v, Cong M v u ∧ 0<v ∧ v+2≤A (j+s*n) ∧
      a*A (j+s*n)<b*v ∧ b*v<(a+1)*A (j+s*n) ∧
      Run (len w) (H (j+s*n)+v) (H (j+s*n+gain w)) := by
  obtain ⟨D,B,i,d,z,bp,H,G⟩ := prepare M pos
  let k := κ+D*i
  have e : i ≤ k := by unfold k;nb [mulL i z]
  obtain ⟨w,r,lo,hi⟩ := cellControl z H l e u
  obtain ⟨q,t,bank⟩ := capital w b bound
  have p : 1 ≤ D*B := posProduct z (unitPos bp)
  have y : q ≤ k+D*B*q := by nb [mulL q p]
  obtain ⟨j,⟨a0,f⟩,g,h⟩ := liftTo (gearSlide (G k e) (D*B*q)) bp (rebase (G k e) r q) (len w)
  rw [← (digits w).1] at g h
  have qj : q≤j := by nb [y,f.symm]
  refine ⟨w,j,den w*D*B,by nb [t,qj],posProduct (posProduct (denPos w) z) (unitPos bp),?_⟩
  intro n
  obtain ⟨c,eq⟩ := g.2
  have F := keepFit (w:=w) (k:=j) (u:=u) (M:=D) (p:=den w*D*B)
      h ⟨B,rfl⟩ ⟨3*c,by nb [eq]⟩ n
  have Y := bankUp bank (Nat.le_trans qj (Nat.le_add_right j (den w*D*B*n)))
  have E : Bank w (j+den w*D*B*n) 0 := by unfold Bank at Y ⊢;nb [Y]
  obtain ⟨v,x,good⟩ := value E F
  obtain ⟨small,high⟩ := inside Y lo hi good
  obtain ⟨a1,a2⟩ := rangeV E good
  refine ⟨weaken d ?_,v,weaken d x,a1,a2,small,high,sound E good⟩
  unfold k at f
  exact ⟨0,i+B*q+B*a0+den w*B*n,by nb [f]⟩
end BMO.Chart
