import Std
namespace Half65

/-- n4,n5,m,k count the internal degrees 4,5,6,7 on the 64 selected
    vertices of the seven-face. Across its fourteen six-faces, a triple
    survives four possible omitted directions. -/
theorem signedIdentity (n4 n5 m k f stars full odd loss : Nat)
    (count : n4+n5+m+k=64) (edges : f=4*n4+5*n5+6*m+7*k)
    (triples : stars=4*(4*n4+10*n5+20*m+35*k)) (sixFull : full=m+7*k)
    (charge : 6*loss+2*stars+21*k+3*odd=14*316+2*full) :
    16*f+10*m+2*loss+37*k+odd=4888 := by omega

/-- A light axis of loss one in the 4,4,8 geometry. Its one-root
    and two-root shores have odd-root incidences 7 and 8 respectively. -/
theorem light448 (pair single m n a b : Nat) (cut : pair+single=598)
    (loss : a+b=1) (two : 16*pair+10*m+2*a+37*2+8=4888)
    (one : 16*single+10*n+2*b+37+7=4888) (cap : single≤304) :
    (pair=296 ∧ single=302 ∧ a=0 ∧ m=7 ∧ n=1) ∨
    (pair=299 ∧ single=299 ∧ a=1 ∧ m=2 ∧ n=6) := by
  have q : single=298 ∨ single=299 ∨ single=300 ∨ single=301 ∨ single=302 := by omega
  have v : a=0 ∨ a=1 := by omega
  rcases q with q|q|q|q|q <;> subst single <;> rcases v with v|v <;> subst a <;> omega

theorem sixLight (l : List Nat) (heavy : Nat) (cnt : l.length=7)
    (res : ∀i∈l,i%5=1) (tot : l.sum+heavy=12) :
    6≤(l.filter (fun z=>z==1)).length := by
  have bound (xs : List Nat) (ha : ∀i∈xs,i%5=1) :
      6*xs.length≤xs.sum+5*(xs.filter (fun z=>z==1)).length := by
    induction xs with
    |nil=>simp
    |cons x t ih=>
      have hx:=ha x (by simp)
      have ht:=ih (fun i hi=>ha i (by simp [hi]))
      by_cases ho:x=1
      · subst x;simp at *;omega
      · have big : 6≤x := by omega
        simp [ho];omega
  have t:=bound l res;omega

#print axioms signedIdentity
#print axioms light448
#print axioms sixLight
end Half65
