import AdS4CFT3.D4FluxActualABJMChiralComplexReflection
import AdS4CFT3.D4FluxActualPureHopfPolynomialExpansion

/-! # Complete maximal-R polynomial edge of the signed chiral complex structure

The literal geometric chiral R rotation is reflected Hopf.
At matter degree n, its maximal charge +n is therefore
equivalent under the actual polynomial reflection to the
ordinary pure holomorphic edge. Transporting the checked
explicit null-coefficient expansion back proves the whole
maximal-R homogeneous polynomial space is exactly spanned
by the genuine mixed chiral modes. It is not the entire
fixed physical Hopf charge harmonic layer; the additional
R saturation is essential. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralMaxRPolynomialSpan
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualScalarNullBidegreeCount (ExDegree4 split)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualIndependentComplexPhaseWeights (mode)
open D4FluxActualABJMChiralMixedComplexStructure (mixedMode mixed_mode_hom true_mixed_harmonic)
open D4FluxActualABJMChiralComplexReflection
  (polyReflect poly_reflect_involutive reflect_hom reflect_mode chiralRotate chiral_reflect_comm)
open D4FluxActualScalarCubicHopfSelection (Charged)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualNullCoframeTransform (polynomialInverse)
open D4FluxActualHolomorphicModeLensSelection (exact_mode_hopf)
open D4FluxActualPureHopfPolynomialExpansion (constructive_expansion coefficient_bidegree)
def RCharged (q:ℤ) (f:P):Prop:=∀t:ℝ,chiralRotate t f=phase q t • f
theorem Rcharge_reflection (q:ℤ) (f:P):RCharged q f↔Charged q (polyReflect f):=by
  constructor
  · intro H t
    have E:=congrArg polyReflect (H t)
    rwa [chiral_reflect_comm,map_smul] at E
  · intro H t
    have E:polyReflect (chiralRotate t f)=polyReflect (phase q t • f):=by
      rw [chiral_reflect_comm,map_smul,H t]
    have T:=congrArg polyReflect E
    simpa only [poly_reflect_involutive] using T
theorem mixed_mode_R_charge (e:Ex):RCharged (e.degree:ℤ) (mixedMode e):=by
  apply (Rcharge_reflection _ _).mpr
  rw [←reflect_mode,poly_reflect_involutive]
  exact exact_mode_hopf e
theorem constructive_mixed_expansion {n:ℕ} {f:P} (hf:f.IsHomogeneous n) (hR:RCharged n f):
    f=∑e∈(polynomialInverse (polyReflect f)).support,
      (polynomialInverse (polyReflect f)).coeff e • mixedMode (split e).1:=by
  have E:=constructive_expansion (reflect_hom hf) ((Rcharge_reflection _ _).mp hR)
  have H:=congrArg polyReflect E
  simp only [poly_reflect_involutive,map_sum,map_smul,reflect_mode] at H
  exact H
theorem mixed_polynomial_span {n:ℕ} {f:P} (hf:f.IsHomogeneous n) (hR:RCharged n f):
    f∈Submodule.span ℂ (Set.range (fun e:ExDegree4 n=>mixedMode e.val)):=by
  rw [constructive_mixed_expansion hf hR]
  apply Submodule.sum_mem
  intro e he
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨⟨(split e).1,(coefficient_bidegree (reflect_hom hf) ((Rcharge_reflection _ _).mp hR) e he).1⟩,rfl⟩
theorem mixed_mode_packet (n:ℕ) (e:ExDegree4 n):
    (mixedMode e.val).IsHomogeneous n∧RCharged n (mixedMode e.val):=by
  constructor
  · simpa only [e.property] using mixed_mode_hom e.val
  · simpa only [e.property] using mixed_mode_R_charge e.val
end AdS4CFT3.D4FluxActualABJMChiralMaxRPolynomialSpan
#print axioms AdS4CFT3.D4FluxActualABJMChiralMaxRPolynomialSpan.mixed_polynomial_span
