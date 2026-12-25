import AdS4CFT3.MellinOddKKDirichletNodeFunctional
/-!
# Factor the *original* leading angular summand, including its w-leg signs

The two reversed column ladders turn into their complementary
positive ladders at total twist V>1. The row pair and two column
pairs then have exactly the signed Dirichlet moments used in the
single-sum collapse. All powers of two and the multinomial are
retained; the reduction is not a proportionality with a free norm.
-/
namespace AdS4CFT3.MellinOddKKPrimaryFourLegFactor
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKIntegerAngular (term core ladder ladder_cast multinomial shell)
open MellinOddKKPrimaryAngularNormalization (positive reflected)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

theorem append (x:ℚ) (i j:ℕ):poch x (i+j)=poch x i*poch (x+i) j:=by
  induction j with
  | zero=>simp [poch]
  | succ j ih=>rw [Nat.add_succ,poch,ih,poch];push_cast;ring

theorem reversed {x:ℚ} (hx:0<x) {J k:ℕ} (h:k≤J):
    poch (1-x-J) k=(-1:ℚ)^k*poch x J/poch x (J-k):=by
  have F:=reflected (x+(J-k:ℕ)) k
  rw [show 1-(x+((J-k:ℕ):ℚ))-k=1-x-J by rw [Nat.cast_sub h];ring] at F
  rw [F]
  have D:poch x (J-k)≠0:=(positive hx _).ne'
  have A:=append x (J-k) k
  rw [Nat.sub_add_cancel h] at A
  rw [A];field_simp [D] <;> ring

def scalar (u A:ℚ) (J m a b c e:ℕ):ℚ:=
  (-1:ℚ)^(a+e)*poch u (c+e)*poch u (a+b)*
    poch (1-A-J) (b+e)*poch (1-A-J) (a+c)*
    poch (A+m) a*poch (-(m:ℚ)) b*poch (-(m:ℚ)) c*poch (A+m) e

theorem stripped (V:ℤ) (J m a b c e:ℕ) (N:a+b+c+e=J):
    (term V J 0 m 0 a b c e:ℚ)=(2:ℚ)^(3*J)*(multinomial J a b c:ℚ)*
      scalar (((V:ℚ)-1)/2) ((V:ℚ)/2) J m a b c e:=by
  unfold term core scalar
  simp only [Nat.mul_zero,Nat.sub_zero,Nat.cast_zero,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one,Int.cast_natCast,ladder_cast]
  push_cast
  rw [show J-a-b=c+e by omega,show J-c-e=a+b by omega,show J-a-c=b+e by omega,
    show J-b-e=a+c by omega,show (2-(V:ℚ)-2*J)/2=1-(V:ℚ)/2-J by ring,
    show (-2*(m:ℚ))/2= -(m:ℚ) by ring]
  simp only [mul_zero,add_zero]
  rw [show ((V:ℚ)+2*m)/2=(V:ℚ)/2+m by ring,
    show 3*J=(c+e)+(a+b)+(b+e)+(a+c)+a+b+c+e by omega]
  simp only [pow_add];ring

def dirichlet (u A:ℚ) (m a b c e:ℕ):ℚ:=
  (-1:ℚ)^(b+c)*B u u (a+b) (c+e)*B (A+m) (-(m:ℚ)) a c*B (A+m) (-(m:ℚ)) e b

theorem relative {u A:ℚ} (hu:0<u) (hA:0<A) (J m a b c e:ℕ) (N:a+b+c+e=J):
    scalar u A J m a b c e=poch (u+u) J*poch A J^2*dirichlet u A m a b c e:=by
  have S:(-1:ℚ)^(a+e)*(-1)^(b+e)*(-1)^(a+c)=(-1)^(b+c):=by
    rw [←pow_add,←pow_add,show a+e+(b+e)+(a+c)=2*(a+e)+(b+c) by omega,pow_add,pow_mul]
    norm_num
  unfold scalar dirichlet B
  rw [reversed hA (by omega:b+e≤J),reversed hA (by omega:a+c≤J),
    show J-(b+e)=a+c by omega,show J-(a+c)=b+e by omega,
    show a+b+(c+e)=J by omega,show A+(m:ℚ)+ -m=A by ring,show e+b=b+e by omega,←S]
  have D:poch (u+u) J≠0:=(positive (by positivity) _).ne'
  have X:poch A (a+c)≠0:=(positive hA _).ne'
  have Y:poch A (b+e)≠0:=(positive hA _).ne'
  rw [show u+u=u*2 by ring] at D ⊢
  field_simp [D,X,Y] <;> ring

theorem actual {V:ℤ} (hV:1<V) (J m a b c e:ℕ) (N:a+b+c+e=J):
    (term V J 0 m 0 a b c e:ℚ)=(shell V J 0 0 0:ℚ)*
      ((multinomial J a b c:ℚ)*dirichlet (((V:ℚ)-1)/2) ((V:ℚ)/2) m a b c e):=by
  have hv:1<(V:ℚ):=by exact_mod_cast hV
  rw [stripped _ _ _ _ _ _ _ N,relative (by linarith) (by linarith) _ _ _ _ _ _ N,
    MellinOddKKPrimaryAngularNormalization.raw,
    show ((V:ℚ)-1)/2+(V-1)/2=V-1 by ring];ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKPrimaryFourLegFactor
