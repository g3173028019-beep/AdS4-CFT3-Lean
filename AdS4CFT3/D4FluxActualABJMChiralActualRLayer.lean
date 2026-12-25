import AdS4CFT3.D4FluxActualABJMChiralRCircleHaar
import AdS4CFT3.D4FluxActualABJMChiralFixedPhysicalChargeSpan

/-! # Intrinsic true Haar maximal-R and signed-Hopf scalar eigenspace

The geometric chiral R circle acts on the grade-zero
physical angular space through the genuine Haar unitary
scalar pullback. Its action on true scalar representatives
agrees with the constructed polynomial rotation. Because
same-degree homogeneous restriction is faithful, the
intrinsic two-circle geometric conditions lift to actual
polynomial charges. The complete selected chiral basis
therefore spans precisely the actual physical scalar
Haar degree-n, R=n, Hopf=q layer, not an abstract label
space or an entire unselected scalar harmonic shell. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralActualRLayer
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualABJMChiralRCircleHaar (chiralTurn actual_eval_chiral_turn)
open D4FluxActualABJMChiralComplexReflection (chiralRotate polyReflect reflect_hom)
open D4FluxActualABJMChiralMaxRPolynomialSpan (RCharged mixed_mode_R_charge)
open D4FluxActualABJMChiralFixedPhysicalChargeSpan
  (ExDegreeCharge chiralChargeLayer chargeVector degreeVector complete_actual_chiral_charge)
open D4FluxActualABJMChiralMixedComplexStructure (mixedMode true_mixed_harmonic mixed_mode_hom)
open D4FluxActualABJMChiralSignedLensModes (mixedVector mixed_vector_hopf)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarRep_injective_hom scalarHaar_rep)
open D4FluxActualTensorPolynomialTT (scalarEmbed scalarEmbed_coeff scalarHarmonic)
open D4FluxActualHaarFormHilbertRestriction (H Grade coordinates restrict restrict_coordinate)
open D4FluxActualHaarFormCircleAction (coordsCLM turn)
open D4FluxActualScalarWeakLensTower (scalarRep_turn scalar_harmonic_equiv)
open D4FluxActualHaarHarmonicOrthogonality (layer)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualNullCoframeTransform (nullX weight polynomialInverse)
open D4FluxActualNullFormGradedShell (nullX_hom)
open D4FluxActualSpinDeckProjection (inverse_hom)
open D4FluxActualScalarCubicHopfSelection (Charged)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxRealSphereAngularMeasure (embed)
open D4FluxRealSpherePolynomialDensity (evalPoly)
def turnR (t:ℝ):H 0→L[ℂ] H 0:=
  (coordsCLM 0).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun s:Grade 0=>(chiralTurn t).comp
      ((ContinuousLinearMap.proj s).comp (coordsCLM 0).toContinuousLinearMap))
theorem turnR_coordinate (t:ℝ) (v:H 0) (s:Grade 0):
    coordinates 0 (turnR t v) s=chiralTurn t (coordinates 0 v s):=by
  change (coordsCLM 0) ((coordsCLM 0).symm (fun s=>chiralTurn t ((coordsCLM 0) v s))) s=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl
theorem scalar_coordinate (f:P) (s:Grade 0):
    coordinates 0 (scalarRep f) s=embed (evalPoly f):=by
  change coordinates 0 (restrict 0 (scalarEmbed f)) s=_
  rw [restrict_coordinate,Finset.card_eq_zero.mp s.property,scalarEmbed_coeff]
theorem actual_R_turn (t:ℝ) (f:P):turnR t (scalarRep f)=scalarRep (chiralRotate t f):=by
  apply (coordinates 0).injective
  funext s
  rw [turnR_coordinate,scalar_coordinate,scalar_coordinate,actual_eval_chiral_turn]
theorem hopf_hom (t:ℝ) {f:P} {n:ℕ} (h:f.IsHomogeneous n):(polyRotate t f).IsHomogeneous n:=by
  have E(i:D4FluxChiralRaritaTwoFormRank.Axis):(phase (weight i) t • nullX i).IsHomogeneous 1:=by
    rw [smul_eq_C_mul]
    exact (nullX_hom i).C_mul _
  have T:=(inverse_hom h).aeval (fun i=>phase (weight i) t • nullX i) E
  simpa only [polyRotate,AlgHom.comp_apply,one_mul] using T
theorem R_hom (t:ℝ) {f:P} {n:ℕ} (h:f.IsHomogeneous n):(chiralRotate t f).IsHomogeneous n:=by
  change (polyReflect (polyRotate t (polyReflect f))).IsHomogeneous n
  exact reflect_hom (hopf_hom t (reflect_hom h))
def actualChiralLayer (n:ℕ) (q:ℤ):Submodule ℂ (H 0):=
  layer 0 n ⊓ ((⨅t:ℝ,LinearMap.ker ((turnR t).toLinearMap-phase (n:ℤ) t • LinearMap.id)) ⊓
    (⨅t:ℝ,LinearMap.ker ((turn 0 t).toLinearMap-phase q t • LinearMap.id)))
theorem actual_mem (n:ℕ) (q:ℤ) (v:H 0):
    v∈actualChiralLayer n q ↔ v∈layer 0 n ∧
      (∀t:ℝ,turnR t v=phase (n:ℤ) t • v) ∧ (∀t:ℝ,turn 0 t v=phase q t • v):=by
  simp [actualChiralLayer,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
theorem Rcharge_lift {n:ℕ} {f:P} (hf:scalarHarmonic n f)
    (h:∀t:ℝ,turnR t (scalarRep f)=phase (n:ℤ) t • scalarRep f):RCharged n f:=by
  intro t
  have A: f.IsHomogeneous n:=(homogeneous_iff _ _).mp hf.1
  apply scalarRep_injective_hom ((homogeneous_iff _ _).mpr (R_hom t A))
  · apply (homogeneous_iff _ _).mpr
    rw [smul_eq_C_mul]
    exact A.C_mul _
  · rw [←actual_R_turn,map_smul,h]
theorem physical_charge_lift {n:ℕ} {q:ℤ} {f:P} (hf:scalarHarmonic n f)
    (h:∀t:ℝ,turn 0 t (scalarRep f)=phase q t • scalarRep f):Charged q f:=by
  intro t
  apply scalarRep_injective_hom (scalar_harmonic_equiv t hf).1
  · apply (homogeneous_iff _ _).mpr
    rw [smul_eq_C_mul]
    exact ((homogeneous_iff _ _).mp hf.1).C_mul _
  · rw [←scalarRep_turn,map_smul,h]
theorem exact_actual_chiral_layer (n:ℕ) (q:ℤ):chiralChargeLayer n q=actualChiralLayer n q:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨e,rfl⟩
    apply (actual_mem _ _ _).mpr
    have F:scalarHarmonic n (mixedMode e.val.val):=by simpa only [e.val.property] using true_mixed_harmonic e.val.val
    refine ⟨(scalarHaar_rep _ _).mpr ⟨_,F,rfl⟩,?_ ,?_⟩
    · intro t
      change turnR t (scalarRep (mixedMode e.val.val))=_
      rw [actual_R_turn,mixed_mode_R_charge e.val.val t,map_smul,e.val.property]
      rfl
    · intro t
      simpa only [chargeVector,degreeVector,e.property] using mixed_vector_hopf e.val.val t
  · intro v hv
    obtain ⟨L,R,Q⟩:=(actual_mem _ _ _).mp hv
    obtain ⟨f,hf,rfl⟩:=(scalarHaar_rep n v).mp L
    exact complete_actual_chiral_charge ((homogeneous_iff _ _).mp hf.1)
      (Rcharge_lift hf R) (physical_charge_lift hf Q)
end AdS4CFT3.D4FluxActualABJMChiralActualRLayer
#print axioms AdS4CFT3.D4FluxActualABJMChiralActualRLayer.exact_actual_chiral_layer
