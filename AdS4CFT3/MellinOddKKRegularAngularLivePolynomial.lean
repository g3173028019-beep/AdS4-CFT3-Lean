import AdS4CFT3.MellinOddKKRegularAngularInnerPolynomial
/-!
# Exact actual live angular summand as a spin polynomial

This is an equality to the original FactoredLiveMark.live,
not just a free polynomial fitting discrete marker samples.
The restriction to an even regular spin is essential to the
phase and Newton support; no clipped spin is claimed here.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKFactoredLiveMark (live)
noncomputable section

def livePoly (z:ℚ) (D x j:ℕ):ℚ[X]:=
  markedPoly z D j*innerPoly z D x j

theorem even_live_exact (z:ℚ) (m D j x:ℕ) (H:D≤m) (K:j≤2*D):
    let M:=2*m
    live (z+D) (z-1/2) z (M-2*D) M M D j x=
      (livePoly z D x j).eval (M:ℚ):=by
  let M:=2*m
  change live (z+D) (z-1/2) z (M-2*D) M M D j x=(livePoly z D x j).eval (M:ℚ)
  have H0:2*D≤M:=by unfold M;omega
  have J0:j≤M:=by omega
  unfold livePoly live
  rw [eval_mul,←original_mark_exact z M D j J0,innerPoly_eval,
    show M-j-(M-2*D)=2*D-j by omega]
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro b hb
  have B0:b≤j:=by have:=mem_range.mp hb;omega
  have BM:b≤M:=by omega
  rw [show M-(M-b)=b by omega,Nat.cast_sub H0]
  push_cast
  rw [show z+(D:ℚ)+((M:ℚ)-2*D)+x=z+M-D+x by ring,
    show 2*(z+(D:ℚ))+((M:ℚ)-b)+((M:ℚ)-2*D)+x=2*(M:ℚ)+2*z+x-b by ring]
  have S:(-1:ℚ)^(M-j)*(-1)^(j-b)=(-1)^b:=by
    rw [←pow_add,show M-j+(j-b)=M-b by omega]
    have E:(-1:ℚ)^M=1:=by unfold M;rw [pow_mul];norm_num
    have Q:=MellinOddKKBarnesCrossedMoment.signed M b BM
    rw [E,one_mul] at Q
    exact Q.symm
  calc
    _=MellinOddKKBandLimitedDescendant.coeff M D j z*
        (x.descFactorial (2*D-j):ℚ)*(j.choose b:ℚ)*
        ((-1:ℚ)^(M-j)*(-1)^(j-b))*B (z-1/2) (z-1/2) b 0*
        poch (z+M-D+x) (j-b)*poch (2*(M:ℚ)+2*z+x-b) b:=by ring
    _=_:=by rw [S];ring

theorem livePoly_degree (z:ℚ) (D x j:ℕ):
    (livePoly z D x j).natDegree≤D+2*j:=by
  unfold livePoly
  exact (natDegree_mul_le_of_le (markedPoly_degree z D j)
    (innerPoly_degree z D x j)).trans (by omega)

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
