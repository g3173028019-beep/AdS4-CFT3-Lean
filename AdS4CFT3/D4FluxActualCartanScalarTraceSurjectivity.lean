import AdS4CFT3.D4FluxActualNullScalarCartanProjection
import AdS4CFT3.D4FluxActualSpinPlaneSphereCharacter
import AdS4CFT3.D4FluxActualFormLaplacianSurjectivity
import AdS4CFT3.D4FluxActualTensorHaarHarmonicLayers

/-! # Actual scalar null trace has fixed four-charge preimages

The previous unrestricted real Laplacian surjectivity works
on actual grade-zero homogeneous forms. Extract its unique
literal scalar coefficient, then invert the genuine null
coordinate transform, including the exact factor two in the
trace relation. Project the resulting homogeneous preimage
onto the full orbital Cartan character using the just-derived
coefficient projector. This constructs an actual preimage
at every degree and each four-weight, independently of rank
or formal harmonic branching.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarTraceSurjectivity
open D4FluxActualNullScalarCartanLaplacian (traceNull true_cartesian_null_trace)
open D4FluxActualNullScalarCartanProjection (ScalarWeightSupport projectCartan project_hom project_weight project_same trace_project)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse poly_left poly_right)
open D4FluxActualSpinPlaneSphereCharacter (nullInverse_homogeneous nullX_homogeneous)
open D4FluxActualNullFormGradedShell (transformed_hom)
open D4FluxActualTensorPolynomialTT (scalarLap scalarEmbed scalarEmbed_euler scalarEmbed_grade scalarEmbed_lap scalarEmbed_inj)
open D4FluxActualTensorHaarHarmonicLayers (scalarEmbed_of_grade_zero)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
open D4FluxActualFormLaplacianSurjectivity (lapMap lap_surjective)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientFormOscillator (euler degree lap)
open D4FluxActualAmbientFormEvaluation (coeff)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff scalarEuler)
open D4FluxRaritaActualPolynomialOps (P)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

theorem actual_real_scalar_lap_preimage (n:ℕ) (f:P) (H:f.IsHomogeneous n):
    ∃g:P,g.IsHomogeneous (n+2)∧scalarLap g=f:=by
  have A:scalarEmbed f∈homogeneous actual (n:ℂ) (0:ℂ):=by
    apply (homogeneous_mem actual _ _ _).mpr
    constructor
    · rw [scalarEmbed_euler,(homogeneous_iff f n).mpr H,map_smul]
    · rw [scalarEmbed_grade,zero_smul]
  have B:scalarEmbed f∈homogeneous actual (n:ℂ) ((0:ℕ):ℂ):=by simpa using A
  obtain ⟨g,G⟩:=lap_surjective n 0 ⟨scalarEmbed f,B⟩
  have Z:degree actual g.val=0:=by
    simpa using ((homogeneous_mem actual _ _ _).mp g.2).2
  have E:scalarEmbed (coeff ∅ g.val)=g.val:=scalarEmbed_of_grade_zero Z
  refine ⟨coeff ∅ g.val,?_,?_⟩
  · apply (homogeneous_iff _ _).mp
    apply scalarEmbed_inj
    rw [←scalarEmbed_euler,map_smul,E,Nat.cast_add]
    exact ((homogeneous_mem actual _ _ _).mp g.2).1
  · apply scalarEmbed_inj
    rw [←scalarEmbed_lap,E]
    exact congrArg Subtype.val G

theorem actual_null_trace_preimage (n:ℕ) (f:P) (H:f.IsHomogeneous n):
    ∃g:P,g.IsHomogeneous (n+2)∧traceNull g=f:=by
  obtain ⟨g,G,E⟩:=actual_real_scalar_lap_preimage n ((2:ℂ) • polynomialTransform f) (by
    rw [smul_eq_C_mul]
    exact (transformed_hom H).C_mul _)
  refine ⟨polynomialInverse g,nullInverse_homogeneous G,?_⟩
  have W:=true_cartesian_null_trace (polynomialInverse g)
  rw [poly_right,E] at W
  have J:polynomialTransform f=polynomialTransform (traceNull (polynomialInverse g)):=
    smul_right_injective P (by norm_num:(2:ℂ)≠0) W
  have K:=congrArg polynomialInverse J
  simpa only [poly_left] using K.symm

theorem actual_cartan_trace_preimage (n:ℕ) (q:Fin 4→ℤ) (f:P)
    (H:f.IsHomogeneous n) (Q:ScalarWeightSupport q f):
    ∃g:P,g.IsHomogeneous (n+2)∧ScalarWeightSupport q g∧traceNull g=f:=by
  obtain ⟨g,G,E⟩:=actual_null_trace_preimage n f H
  refine ⟨projectCartan q g,project_hom G q,project_weight q g,?_⟩
  rw [trace_project,E,project_same Q]

end D4FluxActualCartanScalarTraceSurjectivity
#print axioms AdS4CFT3.D4FluxActualCartanScalarTraceSurjectivity.actual_cartan_trace_preimage
