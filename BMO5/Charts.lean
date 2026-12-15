module

public import BMO5.Lift

@[expose] public section

set_option genInjectivity false

namespace BMO.Chart
open Grid

/- Nonempty itineraries ending in a one-level rise directly into H.
   The affine equation at the first level is
         D v + debt(k) = A(k) C,       v = X − H(k).
   D, C and the debt use positive natural arithmetic only. -/
inductive Word where
  | last
  | stay (suffix : Word)
  | rise (suffix : Word)
open Word

def len : Word → Nat | last => 1 | stay w => len w+1 | rise w => len w+1
def gain : Word → Nat | last => 1 | stay w => gain w | rise w => gain w+1
def den : Word → Nat | last => 3 | stay w => 3*den w | rise w => 3*den w
def top : Word → Nat | last => 1 | stay w => top w | rise w => den w+2*top w
def slope : Word → Nat | last => 1 | stay w => den w+slope w | rise w => den w+slope w
def debt : Word → Nat → Nat
  | last,k => k+3
  | stay w,k => den w*(k+2)+debt w k
  | rise w,k => den w*(k+3)+debt w (k+1)

theorem digits (w : Word) : den w=3^len w ∧ den w=2*slope w+1 ∧ 1≤top w ∧ top w<den w := by
  induction w with
  | last => exact ⟨rfl,rfl,by decide,by decide⟩
  | stay w ih =>
    obtain ⟨e,h,l,u⟩ := ih
    rw [den,len,slope,top,Nat.pow_succ]
    exact ⟨by nb [mulE 3 e],by nb [h],l,by nb [u]⟩
  | rise w ih =>
    obtain ⟨e,h,l,u⟩ := ih
    rw [den,len,slope,top,Nat.pow_succ]
    exact ⟨by nb [mulE 3 e],by nb [h],by nb [l],by nb [mulL 2 u]⟩

theorem denPos (w : Word) : 0<den w := by nb [(digits w).2.1.symm]

theorem drift (w : Word) (k r : Nat) : debt w (k+r) = debt w k+slope w*r := by
  induction w generalizing k with
  | last => rw [debt,debt,slope];nb []
  | stay w ih => rw [debt,debt,slope];nb [ih k]
  | rise w ih =>
    rw [debt,debt,slope,show k+r+1=k+1+r by nb []]
    nb [ih (k+1)]

theorem modest (w : Word) (k : Nat) : slope w ≤ debt w k := by
  induction w generalizing k with
  | last => rw [slope,debt];nb []
  | stay w ih => rw [slope,debt];nb [ih k]
  | rise w ih => rw [slope,debt];nb [ih (k+1)]

def Bank (w : Word) (k q : Nat) := (q+1)*(debt w k+2*den w) ≤ A k

theorem bankUp {w : Word} {k j q : Nat} (h : Bank w k q) (l : k≤j) : Bank w j q := by
  unfold Bank at h ⊢
  induction l with
  | refl => exact h
  | @step i _ ih =>
    change (q+1)*(debt w (i+1)+2*den w) ≤ A (i+1)
    rw [drift,twice]
    nb [mulL (q+1) (modest w i),mulL 2 ih]

theorem rangeV {w : Word} {k v : Nat} (b : Bank w k 0)
    (e : den w*v+debt w k=A k*top w) : 0<v ∧ v+2≤A k := by
  unfold Bank at b
  have h := (digits w).2.2
  have l := mulL (A k) h.1
  have u := mulL (A k) (show top w+1≤den w from h.2)
  constructor
  · exact Nat.le_of_mul_le_mul_left (c:=den w) (by nb [b,l,e.symm]) (denPos _)
  · exact Nat.le_of_mul_le_mul_left (c:=den w) (by nb [e,u,b]) (denPos _)

theorem stepOpen {v k : Nat} (l : 0<v) (u : v+2≤A k) : Edge (H k+v) (H k+(3*v+k+2)) := by
  obtain ⟨r,a⟩ := Nat.le.dest l
  change 1+r=v at a
  exact ⟨k,r,by nb [a,u],by nb [a.symm,baseH k],by nb [mulE 3 a.symm,baseH k]⟩

theorem stepRise {v k n : Nat} (l : 0<v) (u : v+2≤A k) (e : 3*v+k+3=A k+n) :
    Edge (H k+v) (H (k+1)+n) := by
  have h : H k+(3*v+k+2)=H (k+1)+n := by nb [e,(pitch k).symm]
  rw [← h];exact stepOpen l u

/-- No synthetic dynamics here: the algebraic certificate gives an actual
    chain of BMO.Edge to a fatal point, with exactly the indicated length. -/
theorem sound {w : Word} {k v : Nat} (b : Bank w k 0)
    (e : den w*v+debt w k=A k*top w) : Run (len w) (H k+v) (H (k+gain w)) := by
  induction w generalizing k v with
  | last =>
    obtain ⟨l,u⟩ := rangeV b e
    rw [den,debt,top] at e
    have p := stepRise (n:=0) l u (by nb [e])
    exact .more (.root _) p
  | stay w ih =>
    obtain ⟨l,u⟩ := rangeV b e
    unfold Bank at b
    rw [debt,den] at b
    rw [den,top,debt] at e
    have a : Bank w k 0 := by unfold Bank;nb [b]
    exact prepend (stepOpen l u) (ih a (by nb [e]))
  | rise w ih =>
    obtain ⟨l,u⟩ := rangeV b e
    unfold Bank at b
    rw [debt,den] at b
    rw [den,top,debt] at e
    have a : Bank w (k+1) 0 := by unfold Bank;rw [twice];nb [b]
    have lo : A k ≤ 3*v+k+3 := by
      have lower : 1 ≤ top w := (digits w).2.2.1
      exact Nat.le_of_mul_le_mul_left (c:=den w) (by nb [b,mulL (2*A k) lower,e.symm]) (denPos _)
    obtain ⟨n,p⟩ := Nat.le.dest lo
    have f : den w*n+debt w (k+1)=A (k+1)*top w := by
      rw [twice];nb [e,mulE (den w) p]
    rw [gain,show k+(gain w+1)=k+1+gain w by nb []]
    exact prepend (stepRise l u p.symm) (ih a f)

/-- Equality modulo M represented as a balanced equation. -/
def Cong (m x y : Nat) := ∃ i j, x+m*i=y+m*j

def FitWord (w : Word) (k u M : Nat) := Cong (den w*M) (A k*top w) (den w*u+debt w k)

theorem value {w : Word} {k u M : Nat} (b : Bank w k 0) (h : FitWord w k u M) :
    ∃ v, Cong M v u ∧ den w*v+debt w k=A k*top w := by
  obtain ⟨i,j,e⟩ := h
  unfold Bank at b
  have l : M*i≤u+M*j := Nat.le_of_mul_le_mul_left (c:=den w)
    (by nb [e,b,mulL (A k) (digits w).2.2.1]) (denPos _)
  obtain ⟨v,f⟩ := Nat.le.dest l
  exact ⟨v,⟨i,j,by nb [f]⟩,by nb [mulE (den w) f,e.symm]⟩

theorem progress {w : Word} {k u M p : Nat} (h : FitWord w k u M)
    (s : ∃ a, p=den w*M*a) (r : ∃ b, A (k+p)=A k+den w*M*b) :
    FitWord w (k+p) u M := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨a,eq⟩ := s
  obtain ⟨b,x⟩ := r
  refine ⟨i+slope w*a,j+top w*b,?_⟩
  rw [drift]
  nb [e,mulE (top w) x,mulE (slope w) eq.symm]

theorem scaledA (k p : Nat) : A (k+p) = A k*2^p := by unfold A;rw [powerAdd];nb []

theorem keepFit {w : Word} {k u M p : Nat} (h : FitWord w k u M)
    (s : ∃ a, p=den w*M*a) (r : ∃ b, A (k+p)=A k+den w*M*b) (n : Nat) :
    FitWord w (k+p*n) u M := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    apply progress ih s
    obtain ⟨b,e⟩ := r
    refine ⟨b*2^(p*n),?_⟩
    rw [show k+p*n+p=k+p+p*n by nb [],scaledA (k+p),scaledA k (p*n)]
    nb [mulE (2^(p*n)) e]

/-- The two rational size inequalities are strict, not rounded bins. -/
theorem inside {w : Word} {k v a b c d : Nat} (bank : Bank w k b)
    (lo : a*den w < b*top w) (hi : d*top w < c*den w)
    (e : den w*v+debt w k=A k*top w) : a*A k<b*v ∧ d*v<c*A k := by
  unfold Bank at bank
  have g : den w ≤ A k := by nb [bank]
  have l := mulL (A k) (show a*den w+1 ≤ b*top w from lo)
  have r := mulL (A k) (show d*top w+1 ≤ c*den w from hi)
  exact ⟨Nat.le_of_mul_le_mul_left (c:=den w) (by nb [l,mulE b e.symm,bank]) (denPos _),
    Nat.le_of_mul_le_mul_left (c:=den w) (by nb [mulE d e,r,g]) (denPos _)⟩
end BMO.Chart
