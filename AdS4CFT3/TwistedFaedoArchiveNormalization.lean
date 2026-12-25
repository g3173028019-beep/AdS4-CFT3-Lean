import AdS4CFT3.TwistedFaedoSphereExactIndex
import AdS4CFT3.TwistedFlavorPhysical
import AdS4CFT3.TwistedBetheTwoColorResponse
/-! # Matching the sphere fixture to the archive's own four-flavor conventions
The ABJM scattering factor includes the factor y₁y₂. It cancels the
squares of the opposite-sign denominator when y₁=y₂=i. We check this
in the original finite-rank operators, without identifying different
genera or equating their residual magnetic prefactors.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex Finset
open AdS4CFT3.Twisted.AlgebraicBethe AdS4CFT3.Twisted.AlgebraicBethe.Flavor
open AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical

def fourI : Abelian.Four:=fun _=>I
def pack (x X t T:ℂ):Point 2:=Sum.elim ![x,X] ![t,T]

theorem match_scattering {x t:ℂ} (xn:x≠0) (l:x-I*t≠0) (r:x+I*t≠0):
    Abelian.scattering fourI (t/x)=sct x t ∧ score fourI (t/x)=entry x t := by
  let L:=x-I*t;let R:=x+I*t
  have a:1-I*(t/x)=L/x:=by dsimp [L];field_simp [xn]
  have b:I-t/x=(I*R)/x:=by dsimp [R];field_simp [xn];ring_nf;rw [I_sq];ring
  have c:x^2+t^2=L*R:=by dsimp [L,R];ring_nf;rw [I_sq];ring
  have d:L+R=2*x:=by dsimp [L,R];ring
  have ln:L≠0:=l;have rn:R≠0:=r
  constructor
  · change (I*I)*(((1-I*(t/x))*(1-I*(t/x)))/((I-t/x)*(I-t/x)))=(L/R)^2
    rw [a,b];field_simp [xn,I_ne_zero,ln,rn] <;> ring
  · change (t/x)*(-I/(1-I*(t/x))-I/(1-I*(t/x))+1/(I-t/x)+1/(I-t/x))=(-4*I*x*t)/(x^2+t^2)
    rw [a,b,c];field_simp [xn,I_ne_zero,ln,rn];ring_nf;rw [I_sq];linear_combination 2*t*d

theorem ingredients {x X t T:ℂ}(A:Raw x X t T) :
    let z:=pack x X t T
    (∀i j:Fin 2,Abelian.scattering fourI (z (high j)/z (low i))=sct (z (low i)) (z (high j))) ∧
    (∀i j:Fin 2,pairScore fourI z i j=entry (z (low i)) (z (high j))) := by
  let z:=pack x X t T
  have xx:=mul_ne_zero_iff.mp (show x*X≠0 by rw [(raw_chambers A).1];norm_num)
  have d(i j:Fin 2):Abelian.scattering fourI (z (high j)/z (low i))=sct (z (low i)) (z (high j)) ∧
      pairScore fourI z i j=entry (z (low i)) (z (high j)) := by
    have m:z (low i)∈({x,X}:Set ℂ):=by fin_cases i <;>simp [z,pack,low]
    have n:z (high j)∈({t,T}:Set ℂ):=by fin_cases j <;>simp [z,pack,high]
    have e:=A.regular _ m _ n
    apply match_scattering _ e.1 e.2
    fin_cases i
    · exact xx.1
    · exact xx.2
  exact ⟨fun i j=>(d i j).1,fun i j=>(d i j).2⟩

theorem original_rows_from_fixture {x X t T:ℂ} (A:Raw x X t T):
    ∀v:Cartan 2,fourRows 1 1 fourI (pack x X t T) v=1:=by
  have m:=(ingredients A).1
  intro v;rcases v with i|j
  · change (pack x X t T (low i))^1*(∏j,Abelian.scattering fourI (pack x X t T (high j)/pack x X t T (low i)))=1
    simp only [m,Fin.prod_univ_two,pow_one]
    fin_cases i
    · change x*(sct x t*sct x T)=1;simpa only [mul_assoc] using A.gx
    · change X*(sct X t*sct X T)=1;simpa only [mul_assoc] using A.gX
  · change 1*((pack x X t T (high j))^1*(∏i,Abelian.scattering fourI (pack x X t T (high j)/pack x X t T (low i))))=1
    simp only [m,Fin.prod_univ_two,pow_one,one_mul]
    fin_cases j
    · change t*(sct x t*sct X t)=1;simpa only [mul_assoc] using A.gt
    · change T*(sct x T*sct X T)=1;simpa only [mul_assoc] using A.gT

theorem archive_ordinary_determinant {x X t T:ℂ} (A:Raw x X t T) :
    (ordinaryFour 1 1 fourI (pack x X t T)).det=originalJacobian x X t T := by
  let z:=pack x X t T
  let g:=pairScore fourI z
  have hrows:fourRows 1 1 fourI z=(fun _=>1):=funext (original_rows_from_fixture A)
  have ee:Matrix.diagonal (fun _:Cartan 2=>(1:ℂ))=1:=by simp
  have ps:=(ingredients A).2
  change (Matrix.diagonal (fourRows 1 1 fourI z)*jMatrix 1 g).det=_
  rw [hrows,ee,Matrix.one_mul,RelativeCartan.two_color_handle]
  have r0(i j:Fin 2):g i j=entry (z (low i)) (z (high j)):=ps i j
  simp only [r0];change 1^2*(1^2-(entry x t+entry X T)*(entry x T+entry X t))=_
  obtain ⟨ux,ut,_,_,_⟩:=raw_chambers A
  have reg(a)(ha:a∈({x,X}:Set ℂ))(b)(hb:b∈({t,T}:Set ℂ)):a^2+b^2≠0:=
    node_reg (A.regular a ha b hb).1 (A.regular a ha b hb).2
  have e:=entry_inverse ux ut (reg _ (by simp) _ (by simp)) (reg _ (by simp) _ (by simp))
  have f:=entry_inverse ux (mul_comm T t ▸ ut) (reg _ (by simp) _ (by simp)) (reg _ (by simp) _ (by simp))
  unfold originalJacobian;rw [e,f,reciprocal_det];ring

#print axioms archive_ordinary_determinant
end AdS4CFT3.Twisted.FaedoSphere
