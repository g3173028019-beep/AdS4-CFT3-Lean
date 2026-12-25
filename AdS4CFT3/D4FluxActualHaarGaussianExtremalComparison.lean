import AdS4CFT3.D4FluxActualHolomorphicHaarFusion
import AdS4CFT3.D4FluxActualBargmannNormalizedTraceFusion

/-! # Exact extremal angular versus diagonal Gaussian trace normalization

The literal four-flavor protected row label gives the same
occupation vector on the compact angular scalar. Its actual
probability Haar norm and the diagonal Gaussian trace norm
differ by a universal degree factor and by the exact color
count. For 2-to-1 fusion the angular overlap is therefore
exactly √N times the Gaussian model overlap multiplied by
the ratio of the degree factors. This compares two genuinely
calculated pairings, not an identification with the interacting
ABJM three-point function. Bulk action/radial and strong
coupling normalization inputs would still be required. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarGaussianExtremalComparison
open MvPolynomial
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualIndependentComplexPhaseWeights (mode)
open D4FluxActualComplexRadiusDirichletMoments (multiFact)
open D4FluxActualHolomorphicHaarGram (moment)
open D4FluxActualHolomorphicHaarFusion (normalMode amplitude normalized_probability_cubic)
open D4FluxActualBargmannNormalizedTraceFusion (normalizedTrace two_to_one_fusion)
open D4FluxActualUniversalTraceCollisionRelations (Letter plus)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualBargmannTraceWordContractions (rowFact rowFact_pos)
open D4FluxActualBargmannPolynomialGram (gram)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereRotationalGreen (pair)
variable {k:ℕ}
def exponent (r:Letter k):Ex:=Finsupp.equivFunOnFinite.symm r.val
theorem exp_degree (r:Letter k):(exponent r).degree=weight r.val:=by
  rw [Finsupp.degree_eq_sum,weight]
  rfl
theorem exp_factorial (r:Letter k):multiFact (exponent r)=rowFact r.val:=rfl
theorem exponent_plus (r s:Letter k):exponent (plus r s)=exponent r+exponent s:=by
  ext a
  rfl
theorem weight_plus (r s:Letter k):weight (plus r s).val=weight r.val+weight s.val:=by
  unfold weight plus
  simp only [Pi.add_apply,Finset.sum_add_distrib]
def degreeFactor (n:ℕ):ℝ:=Real.sqrt (6/((n+3).factorial:ℝ))
theorem degreeFactor_pos (n:ℕ):0 < degreeFactor n:=
  Real.sqrt_pos_of_pos (div_pos (by norm_num) (by exact_mod_cast Nat.factorial_pos (n+3)))
theorem angular_amplitude (r:Letter k):
    amplitude (exponent r)=degreeFactor (weight r.val)*Real.sqrt (rowFact r.val:ℝ):=by
  unfold amplitude degreeFactor moment
  rw [exp_degree,exp_factorial,show 6*(rowFact r.val:ℝ)/((weight r.val+3).factorial:ℝ)=
    (6/((weight r.val+3).factorial:ℝ))*(rowFact r.val:ℝ) by ring]
  exact Real.sqrt_mul (by positivity) _
def angularFusion (r s:Letter k):ℂ:=
  pair (evalPoly (normalMode (exponent (plus r s))))
    (evalPoly (normalMode (exponent r)*normalMode (exponent s)))/area
theorem angular_exact (r s:Letter k):
    angularFusion r s=((amplitude (exponent (plus r s))/
      (amplitude (exponent r)*amplitude (exponent s)):ℝ):ℂ):=by
  unfold angularFusion
  rw [normalized_probability_cubic,if_pos (exponent_plus r s)]
theorem actual_extremal_comparison {N:ℕ} (hN:0<N) (r s:Letter k):
    angularFusion r s=
      ((degreeFactor (weight r.val+weight s.val)/
        (degreeFactor (weight r.val)*degreeFactor (weight s.val)):ℝ):ℂ)*
      ((Real.sqrt (N:ℝ):ℂ)*
        gram (normalizedTrace N (plus r s)) (normalizedTrace N r*normalizedTrace N s)):=by
  rw [angular_exact,two_to_one_fusion hN]
  simp_rw [angular_amplitude]
  rw [weight_plus]
  have P:0<degreeFactor (weight r.val):=degreeFactor_pos _
  have Q:0<degreeFactor (weight s.val):=degreeFactor_pos _
  have R:0<Real.sqrt (rowFact r.val:ℝ):=Real.sqrt_pos_of_pos (by exact_mod_cast rowFact_pos r.val)
  have S:0<Real.sqrt (rowFact s.val:ℝ):=Real.sqrt_pos_of_pos (by exact_mod_cast rowFact_pos s.val)
  norm_cast
  field_simp [P.ne',Q.ne',R.ne',S.ne'] <;> ring
theorem degree_ratio_sq (r s:Letter k):
    (degreeFactor (weight r.val+weight s.val)/
        (degreeFactor (weight r.val)*degreeFactor (weight s.val)))^2=
    ((weight r.val+3).factorial:ℝ)*((weight s.val+3).factorial:ℝ)/
      (6*((weight r.val+weight s.val+3).factorial:ℝ)):=by
  rw [div_pow,mul_pow]
  unfold degreeFactor
  simp only [Real.sq_sqrt (show (0:ℝ)≤6/((weight r.val+weight s.val+3).factorial:ℝ) by positivity),
    Real.sq_sqrt (show (0:ℝ)≤6/((weight r.val+3).factorial:ℝ) by positivity),
    Real.sq_sqrt (show (0:ℝ)≤6/((weight s.val+3).factorial:ℝ) by positivity)]
  have A:((weight r.val+3).factorial:ℝ)≠0:=by positivity
  have B:((weight s.val+3).factorial:ℝ)≠0:=by positivity
  have C:((weight r.val+weight s.val+3).factorial:ℝ)≠0:=by positivity
  field_simp [A,B,C]
end AdS4CFT3.D4FluxActualHaarGaussianExtremalComparison
#print axioms AdS4CFT3.D4FluxActualHaarGaussianExtremalComparison.actual_extremal_comparison
#print axioms AdS4CFT3.D4FluxActualHaarGaussianExtremalComparison.degree_ratio_sq
