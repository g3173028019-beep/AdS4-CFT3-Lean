import AdS4CFT3.D4FluxActualWeakTensorTTCompleteness
import AdS4CFT3.D4FluxActualTensorFreundRubinMass
import AdS4CFT3.D4FluxRelativeWeakSpectralExhaustion

/-! # Genuine weak TT tensor KK mass spectrum

The actual internal TT weak Hilbert sector is the orthogonal
closure of the positive-degree genuine TT harmonic tensor
layers. Their true intrinsic Lichnerowicz eigenvalue and local
linearized FR Einstein residual give the scalar-mode mass
m²L²=ℓ(ℓ+6)/4 (ℓ≥2). The pointwise round calculation is
transferred to the actual Haar polynomial restrictions, and
the strict quadratic frequency law gives exact exhaustion
of the corresponding weak eigenvectors. No degeneracy formula
for the full tensor tower is assumed; the finite dimensions
are the actual constrained polynomial kernel ranks. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorWeakMassSpectrum
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorHaarHarmonicLayers
open D4FluxActualTensorWeakTests (weakTT)
open D4FluxActualWeakTensorTTCompleteness (physical physical_complete physical_mem_iff physical_orthogonal)
open D4FluxActualTensorIntrinsicConnection (ev)
open D4FluxActualTensorFreundRubinMass (lichnerowicz physical_lichnerowicz massSq delta mass_boundary)
open D4FluxActualHaarFormHilbertRestriction (H coordinates restrict_coordinate)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxActualHaarFormHilbertRestriction (restrict)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxActualAmbientFormEvaluation (coeff)
open MvPolynomial
open scoped InnerProductSpace

theorem scalarRep_eq_of_sphere {f g:P} (h:∀x:Sphere,ev x f=ev x g):scalarRep f=scalarRep g:=by
  apply (coordinates 0).injective
  funext s
  have E:s.1=∅:=Finset.card_eq_zero.mp s.2
  change coordinates 0 (restrict 0 (scalarEmbed f)) s=coordinates 0 (restrict 0 (scalarEmbed g)) s
  rw [restrict_coordinate,restrict_coordinate,E,scalarEmbed_coeff,scalarEmbed_coeff]
  congr 1
  ext x
  simpa only [eval_apply,ev] using h x
theorem tensorRep_eq_of_sphere {T U:Field} (h:∀x:Sphere,∀ij:Idx,ev x (T ij)=ev x (U ij)):
    tensorRep T=tensorRep U:=by
  apply coords.injective
  funext ij
  rw [tensor_coordinate,tensor_coordinate]
  exact scalarRep_eq_of_sphere (fun x=>h x ij)

def massOp (T:Field):Field:=(1/4:ℂ) • (lichnerowicz T-(12:ℂ) • T)
theorem actual_mass {n:ℕ} {T:Field} (h:tensorTT n T):
    tensorRep (massOp T)=(massSq n:ℂ) • tensorRep T:=by
  rw [←map_smul]
  apply tensorRep_eq_of_sphere
  intro x ij
  rcases ij with ⟨i,j⟩
  simp only [massOp,Pi.smul_apply,Pi.sub_apply,ev,smul_eq_C_mul,map_mul,eval_C,map_sub]
  have E:=physical_lichnerowicz h x i j
  -- Rearrange directly using the actual pointwise Lichnerowicz identity.
  simp only [ev] at E
  rw [E]
  unfold massSq
  push_cast
  ring

def frequency (n:ℕ):ℝ:=massSq (n+2)
theorem frequency_inj:Function.Injective frequency:=by
  intro n m H
  unfold frequency massSq at H
  push_cast at H
  have E:((n:ℝ)-(m:ℝ))*((n:ℝ)+(m:ℝ)+10)=0:=by linear_combination 4*H
  have N:(n+m:ℝ)+10≠0:=by positivity
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right N)
instance physical_finite (n:ℕ):Module.Finite ℂ (physical n):=by
  exact Submodule.finiteDimensional_of_le (show physical n ≤ tensorLayer n from inf_le_left)

def weakEigen (lam:ℝ) (v:HT):Prop:=
  ∀n:ℕ,∀T:Field,tensorTT (n+2) T→inner ℂ (tensorRep (massOp T)) v=
    (lam:ℂ)*inner ℂ (tensorRep T) v
theorem weak_iff (lam:ℝ) (v:HT):
    weakEigen lam v↔D4FluxWeakSpectralExhaustion.weak (fun n=>physical (n+2)) frequency lam v:=by
  constructor
  · intro h n w hw
    obtain ⟨T,hT,rfl⟩:=(physical_mem_iff _ _).mp hw
    have E:=h n T hT
    rw [actual_mass hT,inner_smul_left,show (starRingEnd ℂ) (massSq (n+2):ℂ)=(massSq (n+2):ℂ) by simp] at E
    unfold frequency
    linear_combination -E
  · intro h n T hT
    have E:=h n _ ((physical_mem_iff _ _).mpr ⟨T,hT,rfl⟩)
    rw [actual_mass hT,inner_smul_left,show (starRingEnd ℂ) (massSq (n+2):ℂ)=(massSq (n+2):ℂ) by simp]
    unfold frequency at E
    linear_combination -E
theorem layer_eigen (n:ℕ) {v:HT} (hv:v∈physical (n+2)):weakEigen (frequency n) v:=by
  apply (weak_iff _ _).mpr
  intro j w hw
  by_cases E:j=n
  · subst j;simp
  · exact by rw [physical_orthogonal (by omega) hw hv,mul_zero]
theorem full_spectrum (lam:ℝ) (v:HT) (hv:v∈weakTT) (he:weakEigen lam v) (hn:v≠0):
    ∃n:ℕ,lam=frequency n∧v∈physical (n+2):=
  D4FluxRelativeWeakSpectralExhaustion.exhausted
    (fun n=>physical (n+2)) frequency weakTT physical_complete frequency_inj
    (fun n v h=> (weak_iff _ _).mp (layer_eigen n h)) lam v hv ((weak_iff _ _).mp he) hn
theorem standard_weight (n:ℕ):delta (n+2)*(delta (n+2)-3)=frequency n:=mass_boundary (n+2)
end D4FluxActualTensorWeakMassSpectrum
#print axioms AdS4CFT3.D4FluxActualTensorWeakMassSpectrum.full_spectrum
