module

public import BMO5.Balance

@[expose] public section

set_option genInjectivity false

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace BMO.Rotation
open Grid
abbrev Word := List Bool
def ones : Word → Nat
  | [] => 0
  | false :: w => ones w
  | true :: w => ones w + 1
def a : Word → Nat
  | [] => 0
  | false :: w => a w
  | true :: w => 3^w.length + a w
def c : Word → Nat
  | [] => 0
  | false :: w => c w
  | true :: w => 3^w.length + 2*c w

/-- A = B α, R = 5 B r. The two natural slack variables encode signed integers. -/
def aligned (B A R k : Nat) := ∃ u v : Nat,
  2 * 2^k * R + 2*u*B = 3*A + k*B + 2*v*B
def fits (w : Word) (B A R U V : Nat) :=
  3^w.length*A = a w*B + U ∧ 3^w.length*R = c w*(5*B) + 2^(ones w)*V

inductive Path (B : Nat) : Nat → Nat → Nat → Nat → Nat → Prop where
  | nil (A R) : Path B A R A R 0
  | stay {A R U V n} : Path B (3*A) (3*R) U V n → Path B A R U V n
  | rise {A R X Y U V n} : 3*A = X+B → 3*R = 2*Y+5*B →
      Path B X Y U V n → Path B A R U V (n+1)

variable {B A R U V X Y k n : Nat}

theorem factor {d a b t : Nat} (pd : 0<d) (e : d*a=d*b+t) : ∃ x, t=d*x := by
  have h : b ≤ a := Nat.le_of_mul_le_mul_left (by nb [e.symm]) pd
  obtain ⟨x,r⟩ := Nat.le.dest h
  exact ⟨x,by nb [e.symm,mulE d r.symm]⟩

theorem subBack {i j : Nat} (h : i ≤ j) : j-i+i=j := by
  obtain ⟨x,e⟩ := Nat.le.dest h
  rw [←e,Nat.add_comm i x]
  clear e h
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.add_succ x i, Nat.succ_sub_succ, Nat.add_succ, ih]

theorem low {i : Nat} (pos : 0<i) : 1<2^i := by
  cases i with
  | zero => exact False.elim (Nat.not_lt_zero _ pos)
  | succ i =>
    rw [Nat.pow_succ]
    have l : 1 ≤ 2^i := Nat.pow_pos (by decide)
    nb [mulL 2 l]

theorem cmpPow {i : Nat} (pos : 0<i) : 2^i<3^i := by
  cases i with
  | zero => exact False.elim (Nat.not_lt_zero _ pos)
  | succ i =>
    rw [Nat.pow_succ,Nat.pow_succ]
    have l : 1 ≤ 3^i := Nat.pow_pos (by decide)
    nb [mulL 2 (Nat.pow_le_pow_left (by decide : 2≤3) i),l]

theorem cancelGap {x y s t : Nat} (l : s<t) (h : t*x+s*y ≤ t*y+s*x) : x ≤ y := by
  obtain ⟨u,e⟩ := Nat.le.dest l
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ u)
  nb [h,mulE x e,mulE y e.symm]

theorem more (v : Word) : ones v ≤ v.length := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons d v ih =>
    cases d
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

theorem odd3 (n : Nat) : ∃ t, 3^n = 2*t+1 := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨3*t+1,by rw [Nat.pow_succ,e]; nb []⟩

theorem unfoldPath (w : Word) {A R : Nat} (h : fits w B A R U V) :
    Path B A R U V (ones w) := by
  induction w generalizing A R with
  | nil =>
    obtain ⟨p,q⟩ := h
    change 1*A=0*B+U at p
    change 1*R=0*(5*B)+1*V at q
    rw [show A=U by nb [p],show R=V by nb [q]]
    exact .nil _ _
  | cons d w ih =>
    obtain ⟨p,q⟩ := h
    rw [List.length_cons,Nat.pow_succ] at p q
    cases d with
    | false =>
      simp only [a,c,ones] at p q
      exact .stay (ih ⟨by nb [p],by nb [q]⟩)
    | true =>
      simp only [a,c,ones,Nat.pow_succ] at p q
      have pos : 0 < 3^w.length := Nat.pow_pos (by decide)
      have xa : B ≤ 3*A := Nat.le_of_mul_le_mul_left (by nb [p.symm]) pos
      have yr : 5*B ≤ 3*R := Nat.le_of_mul_le_mul_left (by nb [q.symm]) pos
      obtain ⟨X,hx⟩ := Nat.le.dest xa
      obtain ⟨T,ht⟩ := Nat.le.dest yr
      have p' : 3^w.length*X = a w*B + U := by nb [p,mulE (3^w.length) hx]
      have q' : 3^w.length*T = 2*(c w*(5*B)+2^ones w*V) := by nb [q,mulE (3^w.length) ht]
      obtain ⟨t,e⟩ := odd3 w.length
      have evenT : ∃ Y, T=2*Y := by
        rw [e] at q'
        exact factor (a:=c w*(5*B)+2^ones w*V) (b:=t*T) (by decide : 0<2) (by nb [q'.symm])
      obtain ⟨Y,rfl⟩ := evenT
      exact Path.rise (X:=X) (Y:=Y) (by nb [hx.symm]) (by nb [ht.symm])
        (ih ⟨p', Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (by nb [q'])⟩)

/-- Any finite length of past history can be obtained by wrapping the cycle. -/
def past (B A R : Nat) : Nat → Prop
  | 0 => True
  | j+1 => ∃ X Y, ((A=3*X ∧ R=3*Y) ∨ (3*X=A+B ∧ 3*Y=2*R+5*B)) ∧ past B X Y j

theorem shorten (j : Nat) {A R} (h : past B A R (j+1)) : past B A R j := by
  induction j generalizing A R with
  | zero => exact True.intro
  | succ j ih =>
    obtain ⟨X,Y,e,H⟩ := h
    exact ⟨X,Y,e,ih H⟩

theorem Path.transfer (p : Path B A R U V n) (j : Nat) (h : past B A R j) :
    past B U V (j+n) := by
  induction p generalizing j with
  | nil => exact h
  | stay _ ih => exact ih j (shorten j ⟨_,_,.inl ⟨rfl,rfl⟩,h⟩)
  | rise x y _ ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm]
    exact ih (j+1) ⟨_,_,.inr ⟨x,y⟩,h⟩

def bounded (B A R : Nat) := 2*A ≤ B ∧ R ≤ 5*B

theorem Path.bounds (p : Path B A R U V n) (h : bounded B U V) : bounded B A R := by
  induction p with
  | nil => exact h
  | stay _ ih => exact ⟨by nb [(ih h).1],by nb [(ih h).2]⟩
  | rise x y _ ih =>
    exact ⟨Nat.le_of_mul_le_mul_left (c:=3) (by nb [mulE 2 x,(ih h).1]) (by decide),
      Nat.le_of_mul_le_mul_left (c:=3) (by nb [y,mulL 2 (ih h).2]) (by decide)⟩

theorem escape (w : Word) {A R : Nat} (h : fits w B A R A R) (q : 0<ones w) :
    bounded B A R := by
  have small (v : Word) : 2*a v + 1 ≤ 3^v.length ∧ c v + 2^ones v ≤ 3^v.length := by
    induction v with
    | nil => exact ⟨by decide,by decide⟩
    | cons d v ih =>
      cases d <;> simp only [List.length_cons,Nat.pow_succ,a,c,ones]
      · exact ⟨by nb [ih.1],by nb [ih.2]⟩
      · exact ⟨by nb [ih.1],by nb [mulL 2 ih.2]⟩
  have len : 0 < w.length := Nat.lt_of_lt_of_le q (more w)
  have l : 2^ones w < 3^w.length :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (more w)) (cmpPow len)
  have r : 1 < 3^w.length := Nat.lt_of_le_of_lt (Nat.pow_pos (by decide : 0<2)) l
  obtain ⟨s,t⟩ := small w
  obtain ⟨x,y⟩ := h
  constructor
  · exact cancelGap r (by nb [mulE 2 x,mulL B s])
  · exact cancelGap l (by nb [y,mulL (5*B) t])

theorem Path.anchor (p : Path B A R U V n) {k q : Nat}
    (l : k < q) (z : q ≤ k+n) (h : aligned B A R k)
    (b : bounded B U V) (hist : past B A R 2) :
    ∃ X Y S T, 3*S=X+B ∧ 3*T=2*Y+5*B ∧ past B S T 2 ∧
      bounded B X Y ∧ aligned B X Y q := by
  induction p generalizing k with
  | nil => exact False.elim (Nat.not_le_of_gt l z)
  | @stay A R U V n p ih =>
    obtain ⟨u,v,e⟩ := h
    exact ih l z ⟨3*u,3*v+k,by nb [mulE 3 e]⟩ b (shorten 2 ⟨A,R,.inl ⟨rfl,rfl⟩,hist⟩)
  | @rise A R X Y U V n x y p ih =>
    obtain ⟨u,v,e⟩ := h
    have ha : aligned B X Y (k+1) := by
      refine ⟨3*u+5*2^k,3*v+k+1,?_⟩
      rw [Nat.pow_succ]
      nb [mulE 3 e,mulE (2*2^k) y.symm,mulE 3 x]
    cases Nat.eq_or_lt_of_le l with
    | inl eq => exact ⟨X,Y,A,R,x,y,hist,p.bounds b,eq ▸ ha⟩
    | inr lt => exact ih lt (by nb [z]) ha b (shorten 2 ⟨A,R,.inr ⟨x,y⟩,hist⟩)

def primeToThree (B : Nat) := ∀ x, B ≠ 3*x

theorem splitThree (b : Nat) : (∃ x, b=3*x) ∨ primeToThree b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    match b with
    | 0 => exact .inl ⟨0,rfl⟩
    | 1 => exact .inr (by intro x; cases x with
                               | zero => decide
                               | succ x => rw [Nat.mul_succ]; exact Nat.ne_of_lt (by nb []))
    | 2 => exact .inr (by intro x; cases x with
                               | zero => decide
                               | succ x => rw [Nat.mul_succ]; exact Nat.ne_of_lt (by nb []))
    | n+3 =>
      cases ih n (by nb []) with
      | inl e =>
        obtain ⟨x,rfl⟩ := e
        exact .inl ⟨x+1,by nb []⟩
      | inr e =>
        refine .inr ?_
        intro x
        cases x with
        | zero => exact Nat.ne_of_gt (by nb [])
        | succ x => intro h; exact e x (by nb [h])

theorem noOne (unit : primeToThree B) (a b : Nat) (e : 3*a=3*b+B) : False := by
  obtain ⟨x,rfl⟩ := factor (by decide) e
  exact unit x rfl

theorem noTwo (unit : primeToThree B) (a b : Nat) (e : 3*a=3*b+2*B) : False :=
  noOne unit (2*a) (2*b+B) (by nb [mulE 2 e])

/-- At the rise into level 0 the only possible value of (2R-3A)/B is 4.
The previous two levels force 4 then 2, but 2 has no predecessor. -/
theorem impossible {S T : Nat} (unit : primeToThree B) (hb : bounded B X Y)
    (x : 3*S=X+B) (y : 3*T=2*Y+5*B) (past2 : past B S T 2)
    (h : ∃ u v : Nat, 2*Y+2*u*B=3*X+2*v*B) : False := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨hx,hy⟩ := hb
  have pos : 0<B := Nat.pos_of_ne_zero (unit 0)
  have lo : u ≤ v := by
    cases Nat.lt_or_ge v u with
    | inr h => exact h
    | inl l =>
      have H : 2*v*B+2*B ≤ 2*u*B := by nb [mulL (2*B) l]
      have no : 1 ≤ 0 := by nb [mulL 2 H,mulE 2 e,mulL 3 hx,pos]
      exact False.elim (Nat.not_succ_le_zero _ no)
  obtain ⟨i,hi⟩ := Nat.le.dest lo
  have eq : 2*Y=3*X+2*i*B := by nb [e,mulE (2*B) hi.symm]
  have le : i ≤ 5 := Nat.le_of_mul_le_mul_right (c := 2*B)
    (by nb [eq.symm,mulL 2 hy]) (by nb [pos])
  have four : 2*Y=3*X+4*B := by
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
      match i with
      | 0 => exact .inl rfl
      | 1 => exact .inr (.inl rfl)
      | 2 => exact .inr (.inr (.inl rfl))
      | 3 => exact .inr (.inr (.inr (.inl rfl)))
      | 4 => exact .inr (.inr (.inr (.inr (.inl rfl))))
      | 5 => exact .inr (.inr (.inr (.inr (.inr rfl))))
      | i+6 => exact False.elim (Nat.not_le_of_gt (show 5 < i+6 by nb []) le)
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (noTwo unit T (X+B) (by nb [y,eq]))
    · exact False.elim (noOne unit T (X+2*B) (by nb [y,eq]))
    · exact eq
    · exact False.elim (noTwo unit T (X+3*B) (by nb [y,eq]))
    · exact False.elim (noOne unit T (X+4*B) (by nb [y,eq]))
    · have zero : X = 0 := by
        have : 3*X ≤ 0 := by nb [eq.symm,mulL 2 hy]
        exact Nat.eq_zero_of_le_zero (by nb [this])
      exact False.elim (noOne unit S 0 (by nb [x,zero]))
  obtain ⟨a,b,first,prior⟩ := past2
  have w1 : 2*T=6*S+4*B := Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    (by nb [mulE 2 y,mulE 2 four,mulE 6 x.symm])
  rcases first with ⟨_,t⟩|⟨s,t⟩
  · exact noOne unit (2*b) (2*S+B) (by nb [mulE 2 t.symm,w1])
  have w2 : 2*b=12*a+2*B := Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    (by nb [mulE 2 t,mulE 2 w1,mulE 12 s.symm])
  obtain ⟨u,v,second,_⟩ := prior
  rcases second with ⟨_,t'⟩|⟨_,t'⟩
  · exact noTwo unit (2*v) (4*a) (by nb [mulE 2 t'.symm,w2])
  · exact noOne unit v (4*a+2*B) (by nb [t',w2])

theorem stripThree (w : Word) {k q : Nat} (hq : ones w=q)
    (d : 0<B) (prod : ∃ L, 2^q = L*B+1)
    (fit : fits w B A R A R) (align : aligned B A R k)
    (qpos : 0<q) (l : k<q) (par : ∃ j, q=2*j) : False := by
  induction B using Nat.strongRecOn generalizing A R with
  | ind B ih =>
    obtain ⟨L,eq⟩ := prod
    cases splitThree B with
    | inl m =>
      obtain ⟨b,rfl⟩ := m
      obtain ⟨u,v,e⟩ := align
      obtain ⟨f,g⟩ := fit
      have len : ∃ t, w.length=t+1 := by
        cases w with
        | nil => rw [←hq] at qpos; exact False.elim (Nat.not_lt_zero _ qpos)
        | cons _ w => exact ⟨w.length,rfl⟩
      obtain ⟨t,j⟩ := len
      have ha : ∃ x, A=3*x := by
        have : 3*(3^t*A)=3*(a w*b)+A := by rw [j,Nat.pow_succ] at f; nb [f]
        exact factor (by decide) this
      have hr : ∃ y, R=3*y := by
        rw [j,Nat.pow_succ,hq,eq] at g
        have : 3*(3^t*R)=3*(c w*(5*b)+L*b*R)+R := by nb [g]
        exact factor (by decide) this
      obtain ⟨a,rfl⟩ := ha
      obtain ⟨r,rfl⟩ := hr
      have pos : 0<b := Nat.pos_of_ne_zero (fun e => by rw [e] at d; exact Nat.not_lt_zero _ d)
      exact ih b (by nb [pos]) (A:=a) (R:=r) pos ⟨3*L,by nb [eq]⟩
        ⟨Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (by nb [f]),
         Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (by nb [g])⟩
        ⟨u,v,Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (by nb [e])⟩
    | inr m =>
      have p := unfoldPath w fit
      have b := escape w fit (hq.symm ▸ qpos)
      rw [hq] at p
      obtain ⟨j,rfl⟩ := par
      have t := p.transfer 0 True.intro
      have h : past B A R 2 := by
        have : ∀ j i, i ≤ j → past B A R j → past B A R i := by
          intro j i s
          induction s with
          | refl => exact fun h => h
          | step _ ih => exact fun h => ih (shorten _ h)
        have pos : 0<j := Nat.pos_of_ne_zero (fun e => by rw [e] at qpos; exact Nat.not_lt_zero _ qpos)
        exact this _ _ (by nb [mulL 2 pos]) t
      obtain ⟨X,Y,S,T,x,y,z,g,u,v,e⟩ := p.anchor l (by nb []) align b h
      rw [eq] at e
      exact impossible m g x y z ⟨u+L*Y,v+j,by nb [e]⟩

/-- Cleared integer formulation of the cyclic obstruction. B=2^q−1, A=Bα and R=5Br.
The offset 2 in k+2 is absorbed into the even multiple in aligned. -/
theorem noTicket (w : Word) (k A R : Nat) (lo : 0<ones w) (hk : k<ones w)
    (even : ∃ j, ones w=2*j)
    (ha : (3^w.length-1)*A = a w*(2^ones w-1))
    (hr : (3^w.length-2^ones w)*R = c w*(5*(2^ones w-1)))
    (e : aligned (2^ones w-1) A R k) : False := by
  have hi : 2^ones w ≤ 3^w.length :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (more w))
      (Nat.pow_le_pow_left (by decide) _)
  have gt : 1<2^ones w := low lo
  have ne : 0<2^ones w-1 := by nb [(subBack (Nat.le_of_lt gt)).symm,gt]
  apply stripThree w rfl ne ⟨1,by rw [Nat.one_mul,subBack (Nat.le_of_lt gt)]⟩ _ e lo hk even
  constructor
  · have sub := subBack (Nat.le_trans (Nat.le_of_lt gt) hi)
    nb [mulE A sub.symm,ha]
  · have sub := subBack hi
    nb [mulE R sub.symm,hr]

end BMO.Rotation
