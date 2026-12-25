import AdS4CFT3.D4FluxActualTensorWeakMassSpectrum
import AdS4CFT3.D4FluxActualHaarDeckProjection

/-! # Complete actual scalar weak Laplace spectrum on S⁷/ℤₖ

The actual round scalar Laplacian is the traced tangential
Cartesian derivative, with the frame connection trace zero.
The polynomial harmonic restriction thus carries eigenvalue
ℓ(ℓ+6), and its Haar L² span is already dense. The actual
geometric grade-zero Hopf turn preserves each finite layer.
The bounded Reynolds projection gives exactly the full
twisted lens scalar weak spectrum. This is the common
angular source for the external KK spin-two and mixed
internal trace/flux scalar channels.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarWeakLensTower
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorIntrinsicConnection (ev ev_r2)
open D4FluxActualTensorRoughLaplacian (scalar_trace_K)
open D4FluxActualHaarFormGradientAdjoint (projectedDerivative)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarHaar_rep scalar_harmonic_embed)
open D4FluxActualTensorWeakMassSpectrum (scalarRep_eq_of_sphere)
open D4FluxActualHaarHarmonicOrthogonality (layer different_degree total_layers)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualHaarFormCircleAction (turn turn_restrict)
open D4FluxActualFormHopfPullback (polyRotate circle_pullback pullback exteriorRotate)
open D4FluxActualFormCircleCharacter (circle circle_commute)
open D4FluxActualFormHopfGenerator (hopf_euler hopf_degree hopf_lap)
open D4FluxAmbientHarmonicFormSpaces (harmonic_mem)
open D4FluxAmbientFormOscillator (degree euler lap)
open D4FluxActualAmbientExteriorForms (actual)
open scoped TensorProduct
open D4FluxActualHaarDeckProjection
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open MvPolynomial
open scoped InnerProductSpace

def angularPositive (f:P):P:= -∑a:Axis,projectedDerivative a (projectedDerivative a f)
def eigen (n:ℕ):ℝ:=(n:ℝ)*(n+6)
theorem true_eigen {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    scalarRep (angularPositive f)=(eigen n:ℂ) • scalarRep f:=by
  rw [angularPositive,scalar_trace_K n hf.1,hf.2]
  simp only [mul_assoc,map_neg,map_add,map_sub,map_zero,zero_sub,←smul_eq_C_mul,map_smul]
  have R:scalarRep (D4FluxActualTensorIntrinsicConnection.r2*f)=scalarRep f:=
    D4FluxActualScalarHarmonicTop.scalarRep_r2 f
  rw [smul_mul_assoc,map_smul,R]
  unfold eigen
  push_cast
  module
theorem scalar_circle (t:ℝ) (f:P):circle t (scalarEmbed f)=scalarEmbed (polyRotate t f):=by
  rw [circle_pullback,pullback,scalarEmbed_apply,TensorProduct.map_tmul,scalarEmbed_apply]
  simp
theorem scalarRep_turn (t:ℝ) (f:P):turn 0 t (scalarRep f)=scalarRep (polyRotate t f):=by
  change turn 0 t (D4FluxActualHaarFormHilbertRestriction.restrict 0 (scalarEmbed f))=_
  rw [turn_restrict 0 t (by simpa using scalarEmbed_grade f),scalar_circle]
  rfl
theorem scalar_harmonic_equiv (t:ℝ) {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    scalarHarmonic n (polyRotate t f):=by
  apply (scalar_harmonic_embed _ _).mpr
  rw [←scalar_circle]
  have E:=(harmonic_mem actual _ _ _).mp ((scalar_harmonic_embed _ _).mp hf)
  apply (harmonic_mem actual _ _ _).mpr
  exact ⟨⟨by rw [←circle_commute t _ hopf_euler,E.1.1,map_smul],
     by rw [←circle_commute t _ hopf_degree,E.1.2,map_smul]⟩,
     by rw [←circle_commute t _ hopf_lap,E.2,map_zero]⟩
theorem scalar_turn_layer (n:ℕ) (t:ℝ) {v:H 0} (h:v∈layer 0 n):turn 0 t v∈layer 0 n:=by
  obtain ⟨f,hf,rfl⟩:=(scalarHaar_rep n v).mp h
  rw [scalarRep_turn]
  exact (scalarHaar_rep n _).mpr ⟨_,scalar_harmonic_equiv t hf,rfl⟩
def lens (n k:ℕ) (m:ℤ):Submodule ℂ (H 0):=layer 0 n⊓equivariant 0 k m
instance lens_finite (n k:ℕ) (m:ℤ):Module.Finite ℂ (lens n k m):=
  Submodule.finiteDimensional_of_le (show lens n k m≤layer 0 n from inf_le_left)
theorem average_layer (n k:ℕ) (m:ℤ) {v:H 0} (h:v∈layer 0 n):average 0 k m v∈layer 0 n:=by
  rw [average_apply]
  apply (layer 0 n).smul_mem
  apply Submodule.sum_mem
  intro j _
  rw [twist_apply]
  exact (layer 0 n).smul_mem _ (scalar_turn_layer n _ h)
theorem lens_complete (k:ℕ) (m:ℤ) (hk:0<k):
    (⨆n:ℕ,lens n k m).topologicalClosure=equivariant 0 k m:=by
  let S:Submodule ℂ (H 0):=⨆n:ℕ,layer 0 n
  let Q:Submodule ℂ (H 0):=⨆n:ℕ,lens n k m
  change Q.topologicalClosure=equivariant 0 k m
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ (iSup_le (fun n=>show lens n k m ≤ equivariant 0 k m from inf_le_right))
      (equivariant_closed 0 k m)
  · intro v hv
    have hS:v∈S.topologicalClosure:=by
      change v∈(⨆n:ℕ,layer 0 n).topologicalClosure
      rw [total_layers]
      exact Submodule.mem_top
    have mapSmall:S.map (average 0 k m).toLinearMap≤Q:=by
      apply Submodule.map_le_iff_le_comap.mpr
      apply iSup_le
      intro n w hw
      exact (le_iSup (fun n=>lens n k m) n) ⟨average_layer n k m hw,average_fixed 0 k m hk w⟩
    have E:average 0 k m v∈Q.topologicalClosure:=
      ((S.topologicalClosure_map (average 0 k m)).trans (Submodule.topologicalClosure_mono mapSmall)) ⟨v,hS,rfl⟩
    rw [average_same 0 k m hk hv] at E
    exact E
theorem eigen_inj:Function.Injective eigen:=by
  intro n m H
  have E:((n:ℝ)-(m:ℝ))*((n:ℝ)+(m:ℝ)+6)=0:=by unfold eigen at H;linear_combination H
  have N:((n:ℝ)+(m:ℝ)+6)≠0:=by positivity
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right N)
def weakLensEigen (k:ℕ) (m:ℤ) (lam:ℝ) (v:H 0):Prop:=
  D4FluxWeakSpectralExhaustion.weak (fun n=>lens n k m) eigen lam v
def actualWeak (k:ℕ) (m:ℤ) (lam:ℝ) (v:H 0):Prop:=
  ∀n:ℕ,∀f:P,scalarHarmonic n f→scalarRep f∈equivariant 0 k m→
    inner ℂ (scalarRep (angularPositive f)) v=(lam:ℂ)*inner ℂ (scalarRep f) v
theorem actual_weak_iff (k:ℕ) (m:ℤ) (lam:ℝ) (v:H 0):
    actualWeak k m lam v↔weakLensEigen k m lam v:=by
  constructor
  · intro h n w hw
    obtain ⟨f,hf,rfl⟩:=(scalarHaar_rep n w).mp hw.1
    have G:=h n f hf hw.2
    rw [true_eigen hf,inner_smul_left,show (starRingEnd ℂ) (eigen n:ℂ)=(eigen n:ℂ) by simp] at G
    linear_combination -G
  · intro h n f hf he
    have G:=h n _ ⟨(scalarHaar_rep n _).mpr ⟨f,hf,rfl⟩,he⟩
    rw [true_eigen hf,inner_smul_left,show (starRingEnd ℂ) (eigen n:ℂ)=(eigen n:ℂ) by simp]
    linear_combination -G
theorem layer_weak (n k:ℕ) (m:ℤ) {v:H 0} (hv:v∈lens n k m):weakLensEigen k m (eigen n) v:=by
  intro j w hw
  by_cases E:j=n
  · subst j;simp
  · rw [different_degree E hw.1 hv.1,mul_zero]
theorem exact_scalar_lens_spectrum (k:ℕ) (m:ℤ) (hk:0<k) (lam:ℝ) (v:H 0)
    (hv:v∈equivariant 0 k m) (he:weakLensEigen k m lam v) (hn:v≠0):
    ∃n:ℕ,lam=eigen n∧v∈lens n k m:=
  D4FluxRelativeWeakSpectralExhaustion.exhausted _ eigen _ (lens_complete k m hk)
    eigen_inj (fun n v h=>layer_weak n k m h) lam v hv he hn
end D4FluxActualScalarWeakLensTower
#print axioms AdS4CFT3.D4FluxActualScalarWeakLensTower.true_eigen
#print axioms AdS4CFT3.D4FluxActualScalarWeakLensTower.exact_scalar_lens_spectrum
