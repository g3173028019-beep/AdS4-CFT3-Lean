import AdS4CFT3.D4FluxActualABJMChiralMixedComplexStructure
import AdS4CFT3.D4FluxActualHolomorphicHaarGram

/-! # True four-plane Haar Gram in the signed N=2 chiral structure

Reversing the B-plane complex structure does not replace
the actual sphere measure. The independent genuine plane
rotations still give exact monomial orthogonality with
signed plane characters, while each diagonal integrand is
the same real radius monomial. Therefore the actual Haar
Gram of the signed chiral harmonic monomials is the closed
Dirichlet factorial moment. This is a true compact angular
pairing, not an interacting ABJM two-point function. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralMixedHaarGram
open MvPolynomial MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxActualComplexPlaneRadialEuler (Ex radialMon)
open D4FluxActualIndependentComplexPhaseWeights (coordinate sign orbital orbital_mul orbital_prod orbital_power coordinate_radius)
open D4FluxActualABJMChiralMixedComplexStructure (handed mixedCoord mixedMode)
open D4FluxActualHaarFourthEvenMoments (integralPoly integralPoly_apply integral_generator)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxActualComplexRadiusMomentRecurrence (radialMoment)
open D4FluxActualComplexRadiusDirichletMoments (multiFact true_complex_radius_moment)
open D4FluxActualHolomorphicHaarGram (moment moment_pos coordinate_conjugate_eval)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualQuadraticHaarNorm (area_nonzero)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereRotationalGreen (pair integral_pair)
def reversedMode (e:Ex):P:=∏a:Fin 4,coordinate (!handed a) a^(e a)
theorem reversed_sign (a:Fin 4):sign (!handed a)= -sign (handed a):=by
  cases H:handed a <;> simp [sign,H]
theorem orbital_mixed (e:Ex) (a:Fin 4):
    orbital a (mixedMode e)=C (sign (handed a)*(e a:ℂ))*mixedMode e:=by
  rw [mixedMode,orbital_prod a Finset.univ (fun j=>mixedCoord j^(e j))
    (fun j=>if a=j then sign (handed j)*(e j:ℂ) else 0)
    (fun j _=>orbital_power (handed j) a j _)]
  rw [Finset.sum_ite_eq];simp
theorem orbital_reversed (e:Ex) (a:Fin 4):
    orbital a (reversedMode e)=C (-sign (handed a)*(e a:ℂ))*reversedMode e:=by
  rw [reversedMode,orbital_prod a Finset.univ (fun j=>coordinate (!handed j) j^(e j))
    (fun j=>if a=j then sign (!handed j)*(e j:ℂ) else 0)
    (fun j _=>orbital_power (!handed j) a j _)]
  rw [Finset.sum_ite_eq,reversed_sign];simp
theorem reversal_pair (e f:Ex) (a:Fin 4):
    orbital a (reversedMode e*mixedMode f)=C (sign (handed a)*((f a:ℂ)-(e a:ℂ)))*
      (reversedMode e*mixedMode f):=by
  rw [orbital_mul,orbital_mixed,orbital_reversed]
  simp only [neg_mul,map_neg,map_mul,map_sub]
  ring
theorem mixed_radius (e:Ex):reversedMode e*mixedMode e=radialMon e:=by
  rw [reversedMode,mixedMode,←Finset.prod_mul_distrib,radialMon]
  apply Finset.prod_congr rfl
  intro a _
  rw [←mul_pow]
  unfold mixedCoord
  cases H:handed a
  · simp only [H,Bool.not_false]
    rw [mul_comm,coordinate_radius]
  · simp only [H,Bool.not_true,coordinate_radius]
def mixedAngularGram (e f:Ex):ℂ:=integralPoly (reversedMode e*mixedMode f)
theorem mixed_offdiag (e f:Ex) (h:e≠f):mixedAngularGram e f=0:=by
  have W:∃a:Fin 4,e a≠f a:=by
    by_contra! Z
    exact h (Finsupp.ext Z)
  obtain ⟨a,ha⟩:=W
  have E:=integral_generator (evenAxis a) (oddAxis a) (reversedMode e*mixedMode f)
  change integralPoly (orbital a (reversedMode e*mixedMode f))=0 at E
  rw [reversal_pair,←smul_eq_C_mul,map_smul,smul_eq_mul] at E
  have H:sign (handed a)≠0:=by cases Z:handed a <;> simp [sign,Z,Complex.I_ne_zero]
  have J:((f a:ℂ)-(e a:ℂ))≠0:=sub_ne_zero.mpr (by exact_mod_cast Ne.symm ha)
  exact (mul_eq_zero.mp E).resolve_left (mul_ne_zero H J)
theorem mixed_angular_probability (e f:Ex):
    mixedAngularGram e f/area=if e=f then (moment e:ℂ) else 0:=by
  classical
  by_cases H:e=f
  · subst f
    rw [mixedAngularGram,mixed_radius,←radialMoment,true_complex_radius_moment,if_pos rfl,moment]
    push_cast
    have F:((e.degree+3).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [F,area_nonzero]
  · rw [mixed_offdiag e f H,if_neg H,zero_div]
theorem reversed_coordinate_eval (a:Fin 4) (s:Sphere):
    evalPoly (coordinate (!handed a) a) s=conj (evalPoly (mixedCoord a) s):=by
  cases H:handed a
  · simp only [mixedCoord,H,Bool.not_false]
    rw [coordinate_conjugate_eval];simp
  · simpa [mixedCoord,H] using coordinate_conjugate_eval a s
theorem reversed_eval (e:Ex) (s:Sphere):
    evalPoly (reversedMode e) s=conj (evalPoly (mixedMode e) s):=by
  simp only [reversedMode,mixedMode,map_prod,map_pow,ContinuousMap.prod_apply,ContinuousMap.pow_apply,reversed_coordinate_eval]
theorem actual_mixed_pair (e f:Ex):
    pair (evalPoly (mixedMode e)) (evalPoly (mixedMode f))=mixedAngularGram e f:=by
  rw [mixedAngularGram,integralPoly_apply,integral_pair,integral_pair]
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [RCLike.inner_apply',map_mul,ContinuousMap.mul_apply,ContinuousMap.one_apply,
    map_one,one_mul,reversed_eval]
theorem true_mixed_probability_pair (e f:Ex):
    pair (evalPoly (mixedMode e)) (evalPoly (mixedMode f))/area=if e=f then (moment e:ℂ) else 0:=by
  rw [actual_mixed_pair,mixed_angular_probability]
end AdS4CFT3.D4FluxActualABJMChiralMixedHaarGram
#print axioms AdS4CFT3.D4FluxActualABJMChiralMixedHaarGram.true_mixed_probability_pair
