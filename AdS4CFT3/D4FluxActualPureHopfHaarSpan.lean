import AdS4CFT3.D4FluxActualPureHopfPolynomialExpansion
import AdS4CFT3.D4FluxActualHolomorphicHaarGram

/-! # Complete genuine Haar scalar highest Hopf layer

The actual geometric full-circle eigenspace within a degree
layer is exactly the span of the genuine holomorphic monomial
vectors. A scalar Haar representative is faithful at a fixed
degree, so its geometric circle character implies the
polynomial character. The explicit finite support expansion
then proves completeness. The direct actual probability-Haar
Gram proves independence, giving the finite basis without
rank transport of the previous deep tensor null basis.
The lens condition is an additional deck test; the full
charge edge is not the entire lens spectrum. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualPureHopfHaarSpan
open MvPolynomial
open scoped InnerProductSpace
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualIndependentComplexPhaseWeights (mode)
open D4FluxActualScalarNullBidegreeCount (ExDegree4 count4)
open D4FluxActualHolomorphicModeLensSelection (actual_mode_nonzero actual_hopf)
open D4FluxActualPureHopfPolynomialExpansion (complete_polynomial_span genuine_mode_packet)
open D4FluxActualHolomorphicHaarGram (actual_probability_pair)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualTensorTestAdjoints (scalar_pair)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarRep_injective_hom scalarHaar_rep)
open D4FluxActualScalarWeakLensTower (scalarRep_turn scalar_harmonic_equiv)
open D4FluxActualHaarHarmonicOrthogonality (layer)
open D4FluxActualHaarFormCircleAction (turn)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualScalarCubicHopfSelection (Charged)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
def modeVector (n:ℕ) (e:ExDegree4 n):H 0:=scalarRep (mode true e.val)
def pureLayer (n:ℕ):Submodule ℂ (H 0):=layer 0 n ⊓ ⨅t:ℝ,
  LinearMap.ker ((turn 0 t).toLinearMap-phase (n:ℤ) t • LinearMap.id)
theorem pure_mem (n:ℕ) (v:H 0):
    v∈pureLayer n↔v∈layer 0 n∧∀t:ℝ,turn 0 t v=phase (n:ℤ) t • v:=by
  simp [pureLayer,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
    LinearMap.smul_apply,sub_eq_zero]
theorem poly_charge_of_haar {f:P} {n:ℕ} (hf:scalarHarmonic n f)
    (h:∀t:ℝ,turn 0 t (scalarRep f)=phase (n:ℤ) t • scalarRep f):Charged n f:=by
  intro t
  apply scalarRep_injective_hom (scalar_harmonic_equiv t hf).1
  · apply (homogeneous_iff _ _).mpr
    rw [smul_eq_C_mul]
    exact ((homogeneous_iff _ _).mp hf.1).C_mul _
  · rw [←scalarRep_turn,map_smul,h]
theorem vector_mem (n:ℕ) (e:ExDegree4 n):modeVector n e∈pureLayer n:=by
  apply (pure_mem _ _).mpr
  refine ⟨(scalarHaar_rep n _).mpr ⟨_,(genuine_mode_packet n e).1,rfl⟩,?_⟩
  intro t
  simpa only [modeVector,e.property] using actual_hopf e.val t
theorem pure_span (n:ℕ):Submodule.span ℂ (Set.range (modeVector n))=pureLayer n:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨e,rfl⟩
    exact vector_mem n e
  · intro v hv
    obtain ⟨L,C⟩:v∈layer 0 n∧∀t:ℝ,turn 0 t v=phase (n:ℤ) t • v:=(pure_mem _ _).mp hv
    obtain ⟨f,hf,rfl⟩:=(scalarHaar_rep n v).mp L
    have E:=complete_polynomial_span hf (poly_charge_of_haar hf C)
    have G:=Submodule.apply_mem_span_image_of_mem_span scalarRep E
    rw [←Set.range_comp'] at G
    exact G
theorem vector_nonzero (n:ℕ) (e:ExDegree4 n):modeVector n e≠0:=actual_mode_nonzero e.val
theorem vector_orthogonal (n:ℕ) (e f:ExDegree4 n) (h:e≠f):
    inner ℂ (modeVector n e) (modeVector n f)=0:=by
  have H:e.val≠f.val:=fun E=>h (Subtype.ext E)
  have E:=actual_probability_pair e.val f.val
  rw [if_neg H] at E
  rw [modeVector,modeVector,scalar_pair]
  exact (div_eq_zero_iff.mp E).resolve_right D4FluxActualQuadraticHaarNorm.area_nonzero
theorem independent (n:ℕ):LinearIndependent ℂ (modeVector n):=
  linearIndependent_of_ne_zero_of_inner_eq_zero (vector_nonzero n)
    (fun i j h=>vector_orthogonal n i j h)
def actualBasis (n:ℕ):Module.Basis (ExDegree4 n) ℂ (pureLayer n):=
  Module.Basis.span (independent n) |>.map (LinearEquiv.ofEq _ _ (pure_span n))
theorem exact_rank (n:ℕ):Module.finrank ℂ (pureLayer n)=(n+3).choose 3:=by
  rw [Module.finrank_eq_card_basis (actualBasis n),count4]
end AdS4CFT3.D4FluxActualPureHopfHaarSpan
#print axioms AdS4CFT3.D4FluxActualPureHopfHaarSpan.pure_span
#print axioms AdS4CFT3.D4FluxActualPureHopfHaarSpan.exact_rank
