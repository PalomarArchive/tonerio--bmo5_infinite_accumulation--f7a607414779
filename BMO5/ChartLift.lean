module

public import BMO5.Charts

@[expose] public section

set_option genInjectivity false

namespace BMO.Chart
open Grid

/- The lifting lemma works for any base stride D*B, including moduli
   with a ternary part. B must be a unit at three; D need not be. -/
def Unit3 (n : Nat) := ∃ z, n=3*z+1 ∨ n=3*z+2

def Gear (k D B : Nat) := (∃ a, 2^(D*B)=1+3*a) ∧
    ∃ b, A (k+D*B)=A k+3*D*b

def Root (w : Word) (k u D : Nat) := Cong D (A k*top w) (den w*u+debt w k)

theorem ternarySlope (w : Word) : ∃ z, slope w=3*z+1 := by
  induction w with
  | last => exact ⟨0,rfl⟩
  | stay w _ => exact ⟨slope w,by rw [slope];nb [(digits w).2.1]⟩
  | rise w _ => exact ⟨slope w,by rw [slope];nb [(digits w).2.1]⟩

theorem adjust (w : Word) {B : Nat} (h : Unit3 B) (i j : Nat) :
    ∃ s f, i+slope w*B*s=j+3*f := by
  obtain ⟨u,p⟩ := ternarySlope w
  obtain ⟨v,r⟩ := h
  cases r with
  | inl a =>
    refine ⟨j+2*i,i+(u*(3*v+1)+v)*(j+2*i),?_⟩
    rw [p,a];nb []
  | inr a =>
    refine ⟨2*j+i,i+j+(u*(3*v+2)+v)*(2*j+i),?_⟩
    rw [p,a];nb []

theorem gearSlide {k D B : Nat} (g : Gear k D B) (n : Nat) : Gear (k+n) D B := by
  obtain ⟨p,b,e⟩ := g
  refine ⟨p,b*2^n,?_⟩
  rw [show k+n+D*B=k+D*B+n by nb [],scaledA (k+D*B),scaledA k n]
  nb [mulE (2^n) e]

theorem gearSum {k D B : Nat} (g : Gear k D B) (s : Nat) :
    ∃ z, A (k+D*B*s) = A k+3*D*z := by
  induction s with
  | zero => exact ⟨0,rfl⟩
  | succ s ih =>
    obtain ⟨x,a⟩ := ih
    obtain ⟨y,b⟩ := (gearSlide g (D*B*s)).2
    refine ⟨x+y,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc]
    nb [a,b]

theorem gearTriple {k D B : Nat} (g : Gear k D B) : Gear k (3*D) B := by
  obtain ⟨⟨a,e⟩,b,f⟩ := g
  have t : 3*D*B=D*B+D*B+D*B := by nb []
  have r : A k*2^(D*B)=A k+3*D*b := by rw [← scaledA];exact f
  constructor
  · refine ⟨3*a+9*a*a+9*a*a*a,?_⟩
    rw [t,powerAdd,powerAdd,e];nb []
  · refine ⟨b*(1+3*a+3*a*a),?_⟩
    rw [t,← Nat.add_assoc,← Nat.add_assoc,scaledA (k+D*B+D*B),scaledA (k+D*B),f]
    rw [e] at r ⊢
    nb [mulE (2+3*a) r]

theorem liftOnce {w : Word} {k u D B : Nat} (g : Gear k D B) (p : Unit3 B)
    (r : Root w k u D) : ∃ s, Root w (k+D*B*s) u (3*D) := by
  obtain ⟨i,j,e⟩ := r
  obtain ⟨s,f,h⟩ := adjust w p i j
  obtain ⟨z,d⟩ := gearSum g s
  refine ⟨s,f,top w*z,?_⟩
  rw [drift]
  nb [mulE (top w) d,e,mulE D h.symm]

theorem liftTo {w : Word} {k u D B : Nat} (g : Gear k D B) (p : Unit3 B)
    (r : Root w k u D) (t : Nat) :
    ∃ j, (∃ z, j=k+D*B*z) ∧ Gear j (3^t*D) B ∧ Root w j u (3^t*D) := by
  induction t with
  | zero => rw [Nat.pow_zero,Nat.one_mul];exact ⟨k,⟨0,rfl⟩,g,r⟩
  | succ t ih =>
    obtain ⟨l,⟨z,e⟩,v,f⟩ := ih
    obtain ⟨s,h⟩ := liftOnce v p f
    rw [show 3^(t+1)*D=3*(3^t*D) by rw [Nat.pow_succ];nb []]
    exact ⟨_,⟨z+3^t*s,by nb [e]⟩,gearTriple (gearSlide v _),h⟩

theorem capital (w : Word) (q i : Nat) : ∃ k, i≤k ∧ Bank w k q := by
  let s := i+(q+1)*(debt w 0+2*den w+slope w)
  have v : (q+1)*(debt w 0+2*den w+slope w) ≤ s := Nat.le_add_left _ _
  have u : i≤s := Nat.le_add_right _ _
  have p : s+1 ≤ 2^s := Nat.lt_two_pow_self
  have d := drift w 0 (s+s)
  rw [Nat.zero_add] at d
  refine ⟨s+s,by nb [u],?_⟩
  unfold Bank A
  rw [powerAdd]
  nb [mulE (q+1) d,v,mulL (2*s) v,mulL 5 (Nat.mul_le_mul p p)]

end BMO.Chart
