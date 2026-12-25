import AdS4CFT3.D4FluxActualScalarPlaneRotation
import AdS4CFT3.D4FluxActualSpinPlanePolynomialCharge

/-! # Actual scalar orbital plane coefficients

The polynomial action of the literal single-plane rotation is
diagonal in the true null coordinate polynomial basis. The
coefficient equality is exact for arbitrary polynomials, including
mixed complex holomorphic/antiholomorphic occupations. This
computes the orbital phase entering the physical independent
Cartan Spin action.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarPlaneCoefficient
open D4FluxActualScalarPlaneRotation (planePoly planePoly_null)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse poly_left poly_right poly_X)
open D4FluxActualFormHopfPullback (phase_nat_mul phase_sum)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem planeMon_on_support (a:Fin 4) (e:Axis→₀ℕ):
    planeMonWeight a e=∑i∈e.support,(e i:ℤ)*slotPlaneWeight a i:=by
  unfold planeMonWeight
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ H
  rw [Finsupp.notMem_support_iff.mp H,Nat.cast_zero,zero_mul]

theorem plane_monomial_rotation (a:Fin 4) (t:ℝ) (e:Axis→₀ℕ):
    planePoly a t (polynomialTransform (monomial e 1))=
      phase (planeMonWeight a e) t • polynomialTransform (monomial e 1):=by
  rw [←prod_X_pow_eq_monomial,map_prod,map_prod]
  simp only [map_pow,poly_X,planePoly_null,smul_pow]
  rw [Finset.prod_smul,planeMon_on_support,phase_sum]
  simp only [phase_nat_mul]

theorem true_plane_coeff (a:Fin 4) (t:ℝ) (f:P) (e:Axis→₀ℕ):
    (polynomialInverse (planePoly a t (polynomialTransform f))).coeff e=
      phase (planeMonWeight a e) t*f.coeff e:=by
  induction f using MvPolynomial.induction_on' with
  | monomial u r=>
    have E:monomial u r=r • (monomial u 1:P):=by rw [smul_monomial,smul_eq_mul,mul_one]
    rw [E,map_smul,map_smul,plane_monomial_rotation,map_smul,map_smul,poly_left]
    simp only [MvPolynomial.coeff_smul,smul_eq_mul,coeff_monomial]
    by_cases Q:u=e
    · subst u;simp;ring
    · simp [Q,Ne.symm Q]
  | add f g hf hg=>simp only [map_add,MvPolynomial.coeff_add,hf,hg,mul_add]

end D4FluxActualScalarPlaneCoefficient
#print axioms AdS4CFT3.D4FluxActualScalarPlaneCoefficient.true_plane_coeff
