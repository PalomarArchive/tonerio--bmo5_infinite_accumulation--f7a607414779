module

public import BMO5.Tape

@[expose] public section

set_option genInjectivity false

namespace BMO.Tape
open Grid Q

/- X is the doubling section. Z records the two parts of the alternating
   block in the zigzag. Y is the drain section. All clocks count real
   transitions of Tape.step and certify absence of intervening flags. -/
def X (k m : Nat) : C := ⟨d,[],T k (U m [])⟩
def Z (i j m : Nat) : C := ⟨a,I (V i []),O (O (T j (U m [])))⟩
def Y (j m : Nat) : C := ⟨d,[],O (O (T j (U m [])))⟩
def Fin (k : Nat) : C := ⟨f,I (V k []),[]⟩

theorem eb (n : Nat) (l r : W) : Pass (2*n) ⟨b,l,O (T n r)⟩ ⟨b,V n l,O r⟩ := by
  rw [rot0]; exact eastB _ _ _
theorem ee (n : Nat) (l r : W) : Pass (2*n) ⟨e,l,O (T n r)⟩ ⟨e,V n l,O r⟩ := by
  rw [rot0]; exact eastE _ _ _
theorem wd (n : Nat) (l r : W) : Pass (2*n) ⟨d,I (V n l),O (O r)⟩ ⟨d,I l,O (O (T n r))⟩ := by
  rw [rot1,rot0];exact westD _ _ _
theorem wb (n : Nat) (l r : W) : Pass (2*n) ⟨b,O (T n l),I r⟩ ⟨b,O l,I (T n r)⟩ := by
  rw [rot0];exact westB _ _ _

theorem beginX (k : Nat) (w : W) :
    Pass (2*k+2) (step ⟨d,[],T (k+1) w⟩) ⟨e,V (k+1) [],O w⟩ := by
  have p : Pass 2 (step ⟨d,[],T (k+1) w⟩) ⟨e,O (I []),O (T k w)⟩ := ⟨rfl,rfl⟩
  have t := cat p (ee k (O (I [])) w)
  rw [endV] at t
  exact clock (by nb []) t

theorem enter (k m : Nat) : Pass (2*k+5) (step (X (k+1) (m+2))) (Z (k+1) 0 m) := by
  have p : Pass 3 ⟨e,V (k+1) [],O (U (m+2) [])⟩ (Z (k+1) 0 m) := ⟨rfl,rfl⟩
  exact clock (by nb []) (cat (beginX k (U (m+2) [])) p)

theorem exhaust (k : Nat) : Pass (2*k+3) (step (X (k+1) 0)) (Fin (k+1)) := by
  have p : Pass 1 ⟨e,V (k+1) [],O []⟩ (Fin (k+1)) := ⟨rfl,rfl⟩
  exact clock (by nb []) (cat (beginX k []) p)

theorem goB (l : W) (j : Nat) (r : W) :
    Pass (1+2*j) ⟨a,l,O (O (T j r))⟩ ⟨b,V j (I l),O r⟩ := by
  have p : Pass 1 ⟨a,l,O (O (T j r))⟩ ⟨b,I l,O (T j r)⟩ := by
    cases O (T j r) <;> exact ⟨rfl,rfl⟩
  exact cat p (eb j (I l) r)

theorem backD (l : W) (j : Nat) (r : W) :
    Pass (3+2*j) ⟨b,V j l,O (I (I r))⟩ ⟨d,I l,O (O (T j r))⟩ := by
  have p : Pass 3 ⟨b,V j l,O (I (I r))⟩ ⟨d,I (V j l),O (O r)⟩ := ⟨rfl,rfl⟩
  exact cat p (wd j l r)

theorem weave (i j m : Nat) :
    Pass (4*j+4) (Z i j (m+2)) ⟨d,I (I (I (V i []))),O (O (T j (U m [])))⟩ := by
  exact clock (by nb []) (cat (goB (I (V i [])) j (U (m+2) [])) (backD (I (I (V i []))) j (U m [])))

theorem zig (i j m : Nat) : Pass (4*j+8) (Z (i+1) j (m+2)) (Z i (j+2) m) := by
  have p : Pass 4 ⟨d,I (I (I (V (i+1) []))),O (O (T j (U m [])))⟩ (Z i (j+2) m) := by
    change Pass 4 _ ⟨a,I (V i []),O (O (I (O (I (O (T j (U m [])))))))⟩
    cases T j (U m []) <;> exact ⟨rfl,rfl⟩
  exact clock (by nb []) (cat (weave (i+1) j m) p)

def anchor : W := I (O (I (I [])))

theorem emptyLeft (j m : Nat) :
    Pass (6*j+12) (Z 0 j (m+2)) ⟨c,T j anchor,I (O (U m []))⟩ := by
  have p : Pass 8 ⟨d,I (I (I (V 0 []))),O (O (T j (U m [])))⟩
      ⟨c,anchor,I (O (T j (U m [])))⟩ := by
    cases T j (U m []) <;> exact ⟨rfl,rfl⟩
  rw [show I (O (T j (U m [])))=T j (I (O (U m []))) by rw [rot0,rot1]] at p
  exact clock (by nb []) (cat (weave 0 j m) (cat p (eastC j anchor (I (O (U m []))))))

theorem refill (j m : Nat) : Pass (8*j+22) (Z 0 j (m+4)) (X (j+4) m) := by
  have p : Pass 5 ⟨c,T j anchor,I (O (U (m+2) []))⟩
      ⟨b,O (T j anchor),I (I (O (U m [])))⟩ := by
    change Pass 5 ⟨c,T j anchor,I (O (I (I (U m []))))⟩ _
    cases U m [] <;> exact ⟨rfl,rfl⟩
  have h := cat p (wb j anchor (I (O (U m []))))
  rw [endT] at h
  have q : Pass 5 ⟨b,O anchor,I (T (j+1) (U m []))⟩ (X (j+4) m) := ⟨rfl,rfl⟩
  exact clock (by nb []) (cat (emptyLeft j (m+2)) (cat h q))

theorem residualZero (i j : Nat) : Pass (2*i+4*j+8) (Z i j 0) (Y (i+1) (2*j+1)) := by
  let l := I (I (V i []))
  have p : Pass 2 ⟨b,V j l,O (U 0 [])⟩ ⟨a,V j l,I (I [])⟩ := ⟨rfl,rfl⟩
  have h := cat p (westA j l (I []))
  rw [endU] at h
  have r : Pass 3 ⟨a,l,I (U (2*j+1) [])⟩ ⟨d,I (V i []),O (O (U (2*j+1) []))⟩ := ⟨rfl,rfl⟩
  have q : Pass 2 ⟨d,I [],O (O (T i (U (2*j+1) [])))⟩ (Y (i+1) (2*j+1)) := by
    change Pass 2 _ ⟨d,[],O (O (I (O (T i (U (2*j+1) [])))) )⟩
    cases T i (U (2*j+1) []) <;> exact ⟨rfl,rfl⟩
  exact clock (by nb []) (cat (goB (I (V i [])) j (U 0 [])) (cat h (cat r (cat (wd i [] (U (2*j+1) [])) q))))

theorem residualTwo (j : Nat) : Pass (8*j+22) (Z 0 j 2) (Y 0 (2*j+5)) := by
  have p : Pass 3 ⟨c,T j anchor,I (O (U 0 []))⟩ ⟨a,O (T j anchor),I (I [])⟩ := by
    cases T j anchor <;> exact ⟨rfl,rfl⟩
  rw [rot0] at p
  have h := cat p (westA j (O anchor) (I []))
  rw [endU] at h
  have q : Pass 7 ⟨a,O anchor,I (U (2*j+1) [])⟩ (Y 0 (2*j+5)) := ⟨rfl,rfl⟩
  exact clock (by nb []) (cat (emptyLeft j 0) (cat h q))

theorem fromY (j m : Nat) : Pass (3+2*j) (Y j m) ⟨b,V j (O (I [])),O (U m [])⟩ := by
  have p : Pass 3 (Y j m) ⟨b,O (I []),O (T j (U m []))⟩ := by
    unfold Y
    cases T j (U m []) <;> exact ⟨rfl,rfl⟩
  exact cat p (eb j _ _)

theorem slide (j m : Nat) : Pass (4*j+10) (Y j (m+2)) (Y (j+2) m) := by
  have p : Pass 4 ⟨d,I (O (I [])),O (O (T j (U m [])))⟩ (Y (j+2) m) := by
    change Pass 4 _ ⟨d,[],O (O (I (O (I (O (T j (U m [])))))))⟩
    cases T j (U m []) <;> exact ⟨rfl,rfl⟩
  exact clock (by nb []) (cat (fromY j (m+2)) (cat (backD _ j (U m [])) p))

theorem unpack (j : Nat) : Pass (4*j+15) (Y j 1) (X 1 (2*j+6)) := by
  let l := I (O (I []))
  have p : Pass 5 ⟨b,V j (O (I [])),O (U 1 [])⟩ ⟨c,I (V j (O (I []))),O (I (I []))⟩ := ⟨rfl,rfl⟩
  rw [rot1] at p
  have h := cat p (westC j l (I (I [])))
  rw [endU,endU] at h
  have q : Pass 7 ⟨c,l,O (U (2*j+1+1) [])⟩ (X 1 (2*j+6)) := ⟨rfl,rfl⟩
  exact clock (by nb []) (cat (fromY j 1) (cat h q))
end BMO.Tape
