import AdS4CFT3.D4FluxActualIndependentComplexPhaseWeights
import AdS4CFT3.D4FluxActualComplexRadiusDirichletMoments
import AdS4CFT3.D4FluxActualQuadraticHaarNorm

/-! # True all-order holomorphic angular Gram of the four physical planes

The actual complex-coordinate monomial fields on the round
S⁷ sphere have exact independent plane charges. The checked
orbital Green identity makes different occupation vectors
orthogonal (not merely differing total Hopf charges).
On the diagonal the actual integral equals the complex-radius
Dirichlet moment. This computes genuine angular overlaps of
the actual continuous sphere fields, with probability
normalization divided by the true nonzero area. It is
independent of the pending general highest-Hopf Haar basis
transport and is not a full SCFT two-point function. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicHaarGram
open MeasureTheory MvPolynomial
open scoped ComplexConjugate InnerProductSpace
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxRealSphereRotationalGreen (pair integral_pair)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxActualComplexPlaneRadialEuler (Ex radialMon)
open D4FluxActualIndependentComplexPhaseWeights (coordinate sign mode orbital orbital_pair conjugate_product_radius)
open D4FluxActualComplexRadiusMomentRecurrence (radialMoment)
open D4FluxActualComplexRadiusDirichletMoments (multiFact true_complex_radius_moment)
open D4FluxActualHaarFourthEvenMoments (integralPoly integralPoly_apply integral_generator)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualQuadraticHaarNorm (area_nonzero)
set_option backward.isDefEq.respectTransparency false
def angularGram (e f:Ex):ℂ:=integralPoly (mode false e*mode true f)
theorem angular_offdiag (e f:Ex) (h:e≠f):angularGram e f=0:=by
  have W:∃a:Fin 4,e a≠f a:=by
    by_contra! Z
    exact h (Finsupp.ext Z)
  obtain ⟨a,ha⟩:=W
  have E:=integral_generator (evenAxis a) (oddAxis a) (mode false e*mode true f)
  change integralPoly (orbital a (mode false e*mode true f))=0 at E
  rw [orbital_pair,←smul_eq_C_mul,map_smul,smul_eq_mul] at E
  have F:Complex.I*((f a:ℂ)-(e a:ℂ))≠0:=mul_ne_zero Complex.I_ne_zero
    (sub_ne_zero.mpr (by exact_mod_cast Ne.symm ha))
  exact (mul_eq_zero.mp E).resolve_left F
theorem angular_diagonal (e:Ex):angularGram e e=radialMoment e:=by
  rw [angularGram,conjugate_product_radius,radialMoment]
theorem exact_angular_gram (e f:Ex):
    angularGram e f=if e=f then area*6*(multiFact e:ℂ)/((e.degree+3).factorial:ℂ) else 0:=by
  classical
  by_cases H:e=f
  · subst f
    rw [if_pos rfl,angular_diagonal,true_complex_radius_moment]
  · rw [if_neg H,angular_offdiag e f H]
def moment (e:Ex):ℝ:=6*(multiFact e:ℝ)/((e.degree+3).factorial:ℝ)
theorem multiFact_pos (e:Ex):0 < multiFact e:=Finset.prod_pos (fun _ _=>Nat.factorial_pos _)
theorem moment_pos (e:Ex):0 < moment e:=div_pos (mul_pos (by norm_num) (by exact_mod_cast multiFact_pos e))
  (by exact_mod_cast Nat.factorial_pos (e.degree+3))
theorem probability_angular_gram (e f:Ex):
    angularGram e f/area=if e=f then (moment e:ℂ) else 0:=by
  classical
  rw [exact_angular_gram]
  by_cases H:e=f
  · rw [if_pos H,if_pos H,moment]
    push_cast
    have F:((e.degree+3).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [F,area_nonzero]
  · simp [H]
theorem coordinate_conjugate_eval (a:Fin 4) (s:Sphere):
    evalPoly (coordinate false a) s=conj (evalPoly (coordinate true a) s):=by
  simp [eval_apply,coordinate,sign,complexify,map_add,map_mul]
theorem mode_conjugate_eval (e:Ex) (s:Sphere):
    evalPoly (mode false e) s=conj (evalPoly (mode true e) s):=by
  simp only [mode,map_prod,map_pow,ContinuousMap.prod_apply,ContinuousMap.pow_apply,coordinate_conjugate_eval]
theorem actual_pair (e f:Ex):
    pair (evalPoly (mode true e)) (evalPoly (mode true f))=angularGram e f:=by
  rw [angularGram,integralPoly_apply,integral_pair,integral_pair]
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [RCLike.inner_apply',map_mul,ContinuousMap.mul_apply,ContinuousMap.one_apply,
    map_one,one_mul,mode_conjugate_eval]
theorem actual_probability_pair (e f:Ex):
    pair (evalPoly (mode true e)) (evalPoly (mode true f))/area=
      if e=f then (moment e:ℂ) else 0:=by rw [actual_pair,probability_angular_gram]
end AdS4CFT3.D4FluxActualHolomorphicHaarGram
#print axioms AdS4CFT3.D4FluxActualHolomorphicHaarGram.actual_probability_pair
