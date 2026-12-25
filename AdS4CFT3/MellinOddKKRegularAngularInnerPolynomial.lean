import AdS4CFT3.MellinOddKKRegularAffineRisingPolynomial
import AdS4CFT3.MellinOddKKRegularMarkedCoefficientPolynomial
/-!
# True signed angular beta numerator at one marked displacement

For M even and M≥2D the two original angular ladders become
(M+z−D+x)_{j-b} and (2M+2z+x−b)_b. Both have fixed lengths;
their product has degree at most j in spin. The beta weight,
binomial, spin parity, and observed falling factor are preserved.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKRadialSuccessorWeightRatio (risingPoly risingPoly_eval risingPoly_degree)
noncomputable section

def innerBetaPoly (z:ℚ) (D x j:ℕ):ℚ[X]:=
  ∑b∈range (j+1),
    C ((j.choose b:ℚ)*(-1:ℚ)^b*B (z-1/2) (z-1/2) b 0)*
      risingPoly (z-D+x) (j-b)*affineRisingPoly 2 (2*z+x-b) b

def innerPoly (z:ℚ) (D x j:ℕ):ℚ[X]:=
  C (x.descFactorial (2*D-j):ℚ)*innerBetaPoly z D x j

theorem innerBetaPoly_eval (z M:ℚ) (D x j:ℕ):
    (innerBetaPoly z D x j).eval M=
      ∑b∈range (j+1),(j.choose b:ℚ)*(-1:ℚ)^b*B (z-1/2) (z-1/2) b 0*
        poch (z+M-D+x) (j-b)*poch (2*M+2*z+x-b) b:=by
  unfold innerBetaPoly
  change (evalRingHom M) _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro b hb
  change (_ : ℚ[X]).eval M = _
  rw [eval_mul,eval_mul,eval_C,risingPoly_eval,affineRisingPoly_eval,
    show M+(z-(D:ℚ)+x)=z+M-D+x by ring,
    show 2*M+(2*z+(x:ℚ)-b)=2*M+2*z+x-b by ring]

theorem innerPoly_eval (z M:ℚ) (D x j:ℕ):
    (innerPoly z D x j).eval M=
      (x.descFactorial (2*D-j):ℚ)*
        ∑b∈range (j+1),(j.choose b:ℚ)*(-1:ℚ)^b*B (z-1/2) (z-1/2) b 0*
          poch (z+M-D+x) (j-b)*poch (2*M+2*z+x-b) b:=by
  unfold innerPoly
  rw [eval_mul,eval_C,innerBetaPoly_eval]

theorem innerBetaPoly_degree (z:ℚ) (D x j:ℕ):
    (innerBetaPoly z D x j).natDegree≤j:=by
  unfold innerBetaPoly
  apply natDegree_sum_le_of_forall_le
  intro b hb
  have H:b≤j:=by have:=mem_range.mp hb;omega
  have E:=natDegree_mul_le_of_le
    ((natDegree_C_mul_le ((j.choose b:ℚ)*(-1:ℚ)^b*B (z-1/2) (z-1/2) b 0) (risingPoly (z-D+x) (j-b))).trans (risingPoly_degree (z-D+x) (j-b)))
    (affineRisingPoly_degree 2 (2*z+x-b) b)
  exact E.trans (by omega)

theorem innerPoly_degree (z:ℚ) (D x j:ℕ):
    (innerPoly z D x j).natDegree≤j:=by
  unfold innerPoly
  exact (natDegree_C_mul_le _ _).trans (innerBetaPoly_degree z D x j)

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
