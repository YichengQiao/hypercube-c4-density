import Std

namespace FourCuts69
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Horizontal capacities in a five-cube and a four-cube, respectively. -/
def cap5 (n : Nat) := min (32+4*n) (min (40+n-n%2) 48)
def cap4 (n : Nat) := min (12+3*n) 18

/-- Index order is the binary address 0,1,...,7, with a 1 on each chosen side. -/
structure Row where
  z : Nat
  a : Nat
  b : Nat
  ab : Nat
  c : Nat
  ac : Nat
  bc : Nat
  abc : Nat
def Row.eval (r : Row) (f : Nat → Nat) :=
  f r.z + f r.a + f r.b + f r.ab + f r.c + f r.ac + f r.bc + f r.abc
def layout (u v w t : Nat) : Row :=
  ⟨4+u+v+w-t,12-u-v+t,12-u-w+t,u-t,12-v-w+t,v-t,w-t,t⟩

private theorem table (u v w : Fin 2) (t : Fin 6) :
    let r:=layout (4+u.val) (4+v.val) (4+w.val) t.val
    t.val ≤ 4+u.val → t.val ≤ 4+v.val → t.val ≤ 4+w.val →
    r.z≤16 → 340≤r.eval cap5 → 14≤r.z :=by decide +revert +kernel

def valid (k : Nat) := 4≤k ∧ k≤5
theorem triple (r : Row) (n : r.eval id=40)
    (a : r.a+r.ab+r.ac+r.abc=12) (b : r.b+r.ab+r.bc+r.abc=12)
    (c : r.c+r.ac+r.bc+r.abc=12)
    (ab : valid (r.ab+r.abc)) (ac : valid (r.ac+r.abc)) (bc : valid (r.bc+r.abc))
    (z : r.z≤16) (ordinary : 340≤r.eval cap5) : 14≤r.z :=by
  unfold valid at ab ac bc
  let u : Fin 2:=⟨r.ab+r.abc-4,by omega⟩
  let v : Fin 2:=⟨r.ac+r.abc-4,by omega⟩
  let w : Fin 2:=⟨r.bc+r.abc-4,by omega⟩
  let t : Fin 6:=⟨r.abc,by omega⟩
  have uu : 4+u.val=r.ab+r.abc:=by simp only [u];omega
  have vv : 4+v.val=r.ac+r.abc:=by simp only [v];omega
  have ww : 4+w.val=r.bc+r.abc:=by simp only [w];omega
  have e : layout (r.ab+r.abc) (r.ac+r.abc) (r.bc+r.abc) r.abc=r:=by
    cases r
    simp only [Row.eval,id] at n a b c ab ac bc
    simp only [layout]
    congr <;> omega
  have test:=table u v w t
  rw [uu,vv,ww] at test
  simp only [t,e] at test
  exact test (by omega) (by omega) (by omega) z ordinary


abbrev Cells := Fin 16 → Nat
def sum16 (m : Cells) := m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 + m 8 + m 9 + m 10 + m 11 + m 12 + m 13 + m 14 + m 15
def A (m : Cells) := m 1 + m 3 + m 5 + m 7 + m 9 + m 11 + m 13 + m 15
def B (m : Cells) := m 2 + m 3 + m 6 + m 7 + m 10 + m 11 + m 14 + m 15
def C (m : Cells) := m 4 + m 5 + m 6 + m 7 + m 12 + m 13 + m 14 + m 15
def D (m : Cells) := m 8 + m 9 + m 10 + m 11 + m 12 + m 13 + m 14 + m 15
def AB (m : Cells) := m 3 + m 7 + m 11 + m 15
def AC (m : Cells) := m 5 + m 7 + m 13 + m 15
def AD (m : Cells) := m 9 + m 11 + m 13 + m 15
def BC (m : Cells) := m 6 + m 7 + m 14 + m 15
def BD (m : Cells) := m 10 + m 11 + m 14 + m 15
def CD (m : Cells) := m 12 + m 13 + m 14 + m 15
def omitA (m : Cells) : Row :=
  ⟨m 0+m 1, m 2+m 3, m 4+m 5, m 6+m 7, m 8+m 9, m 10+m 11, m 12+m 13, m 14+m 15⟩
def omitB (m : Cells) : Row :=
  ⟨m 0+m 2, m 1+m 3, m 4+m 6, m 5+m 7, m 8+m 10, m 9+m 11, m 12+m 14, m 13+m 15⟩
def omitC (m : Cells) : Row :=
  ⟨m 0+m 4, m 1+m 5, m 2+m 6, m 3+m 7, m 8+m 12, m 9+m 13, m 10+m 14, m 11+m 15⟩
def omitD (m : Cells) : Row :=
  ⟨m 0+m 8, m 1+m 9, m 2+m 10, m 3+m 11, m 4+m 12, m 5+m 13, m 6+m 14, m 7+m 15⟩

/-- Four selected axes and the 16 actual counts of missing heavy positions. -/
structure Margins (m : Cells) : Prop where
  cap : ∀x,m x≤8
  all : sum16 m=40
  a : A m=12
  b : B m=12
  c : C m=12
  d : D m=12
  ab : valid (AB m)
  ac : valid (AC m)
  ad : valid (AD m)
  bc : valid (BC m)
  bd : valid (BD m)
  cd : valid (CD m)

structure Bounds (m : Cells) : Prop where
  a : 340≤(omitA m).eval cap5
  b : 340≤(omitB m).eval cap5
  c : 340≤(omitC m).eval cap5
  d : 340≤(omitD m).eval cap5
  joint : 255≤sum16 (fun x=>cap4 (m x))

private theorem lowA (m : Cells) (h : Margins m) (r : Bounds m) :
    14≤m 0+m 1:=by
  apply triple (omitA m) _ _ _ _ _ _ _ _ r.a
  · have l:=h.all
    simp only [omitA,Row.eval,id,sum16] at *
    omega
  · have l:=h.b
    simp only [omitA,B] at *
    omega
  · have l:=h.c
    simp only [omitA,C] at *
    omega
  · have l:=h.d
    simp only [omitA,D] at *
    omega
  · have l:=h.bc
    simp only [omitA,BC,valid] at *
    omega
  · have l:=h.bd
    simp only [omitA,BD,valid] at *
    omega
  · have l:=h.cd
    simp only [omitA,CD,valid] at *
    omega
  · have u:=h.cap 0
    have v:=h.cap 1
    simp only [omitA]
    omega

private theorem lowB (m : Cells) (h : Margins m) (r : Bounds m) :
    14≤m 0+m 2:=by
  apply triple (omitB m) _ _ _ _ _ _ _ _ r.b
  · have l:=h.all
    simp only [omitB,Row.eval,id,sum16] at *
    omega
  · have l:=h.a
    simp only [omitB,A] at *
    omega
  · have l:=h.c
    simp only [omitB,C] at *
    omega
  · have l:=h.d
    simp only [omitB,D] at *
    omega
  · have l:=h.ac
    simp only [omitB,AC,valid] at *
    omega
  · have l:=h.ad
    simp only [omitB,AD,valid] at *
    omega
  · have l:=h.cd
    simp only [omitB,CD,valid] at *
    omega
  · have u:=h.cap 0
    have v:=h.cap 2
    simp only [omitB]
    omega

private theorem lowC (m : Cells) (h : Margins m) (r : Bounds m) :
    14≤m 0+m 4:=by
  apply triple (omitC m) _ _ _ _ _ _ _ _ r.c
  · have l:=h.all
    simp only [omitC,Row.eval,id,sum16] at *
    omega
  · have l:=h.a
    simp only [omitC,A] at *
    omega
  · have l:=h.b
    simp only [omitC,B] at *
    omega
  · have l:=h.d
    simp only [omitC,D] at *
    omega
  · have l:=h.ab
    simp only [omitC,AB,valid] at *
    omega
  · have l:=h.ad
    simp only [omitC,AD,valid] at *
    omega
  · have l:=h.bd
    simp only [omitC,BD,valid] at *
    omega
  · have u:=h.cap 0
    have v:=h.cap 4
    simp only [omitC]
    omega

private theorem lowD (m : Cells) (h : Margins m) (r : Bounds m) :
    14≤m 0+m 8:=by
  apply triple (omitD m) _ _ _ _ _ _ _ _ r.d
  · have l:=h.all
    simp only [omitD,Row.eval,id,sum16] at *
    omega
  · have l:=h.a
    simp only [omitD,A] at *
    omega
  · have l:=h.b
    simp only [omitD,B] at *
    omega
  · have l:=h.c
    simp only [omitD,C] at *
    omega
  · have l:=h.ab
    simp only [omitD,AB,valid] at *
    omega
  · have l:=h.ac
    simp only [omitD,AC,valid] at *
    omega
  · have l:=h.bc
    simp only [omitD,BC,valid] at *
    omega
  · have u:=h.cap 0
    have v:=h.cap 8
    simp only [omitD]
    omega

private theorem flat (n : Nat) : cap4 n ≤ 18 := Nat.min_le_right _ _
private theorem rising (n : Nat) : cap4 n ≤ 12+3*n := Nat.min_le_left _ _

theorem impossible (m : Cells) (h : Margins m) (r : Bounds m) : False :=by
  have z:=h.cap 0
  have a:=lowA m h r
  have b:=lowB m h r
  have c:=lowC m h r
  have d:=lowD m h r
  have n:=h.all
  have q:=r.joint
  simp only [sum16] at n q
  have v0:=flat (m 0)
  have v1:=flat (m 1)
  have v2:=flat (m 2)
  have v3:=rising (m 3)
  have v4:=flat (m 4)
  have v5:=rising (m 5)
  have v6:=rising (m 6)
  have v7:=rising (m 7)
  have v8:=flat (m 8)
  have v9:=rising (m 9)
  have v10:=rising (m 10)
  have v11:=rising (m 11)
  have v12:=rising (m 12)
  have v13:=rising (m 13)
  have v14:=rising (m 14)
  have v15:=rising (m 15)
  omega

/-- Each heavy edge position in product coordinates is selected once by
    the four-bit pattern and the three residual address bits. -/
abbrev HoleBits := Fin 16 → Fin 8 → Bool
def counts (g : HoleBits) (x : Fin 16) := ((List.finRange 8).filter (g x)).length
theorem countsCap (g : HoleBits) (x : Fin 16) : counts g x ≤ 8 := by
  exact List.length_filter_le _ _

theorem noFour (g : HoleBits) (n : sum16 (counts g)=40)
    (a : A (counts g)=12) (b : B (counts g)=12)
    (c : C (counts g)=12) (d : D (counts g)=12)
    (ab : valid (AB (counts g))) (ac : valid (AC (counts g))) (ad : valid (AD (counts g)))
    (bc : valid (BC (counts g))) (bd : valid (BD (counts g))) (cd : valid (CD (counts g)))
    (r : Bounds (counts g)) : False :=
  impossible (counts g) ⟨countsCap g,n,a,b,c,d,ab,ac,ad,bc,bd,cd⟩ r

#print axioms noFour
#print axioms impossible
#print axioms triple
end FourCuts69
