import AdS4CFT3.D4FluxActualScalarWeakLensTower
import Mathlib.Data.Finsupp.Weight

/-! # Exact unique untwisted massless external spin-two angular wave

Every actual homogeneous degree-zero scalar harmonic is a
constant polynomial, not just a prescribed representation
label. Its Haar restriction is nonzero when the coefficient
is nonzero. Thus the genuine massless scalar angular sector
on S⁷/ℤₖ is one-dimensional precisely for the trivial deck
character, with no extra zero mass harmonic modes.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarLensGravitonGround
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (scalarHarmonic scalarLap)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler eigen_coeff)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarHaar_rep scalarRep_injective_hom)
open D4FluxActualScalarWeakLensTower (lens scalarRep_turn eigen weakLensEigen exact_scalar_lens_spectrum)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualHaarHarmonicOrthogonality (layer)
open D4FluxActualHaarDeckProjection (equivariant equivariant_mem)
open D4FluxActualHaarFormCircleAction (turn)
open D4FluxActualFormHopfPullback (polyRotate_C)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff phase_zero_charge)
open MvPolynomial

theorem constant_harmonic (c:ℂ):scalarHarmonic 0 (C c):=by
  simp [scalarHarmonic,scalarEuler,D4FluxActualTensorPolynomialTT.scalarLap_apply]
theorem harmonic_zero_constant {f:P} (h:scalarHarmonic 0 f):f=C (f.coeff 0):=by
  ext e
  by_cases E:e=0
  · subst e;simp
  · rw [coeff_C,if_neg E]
    by_contra N
    have G:=eigen_coeff f 0 (by simpa using h.1) e N
    have D:e.degree=0:=by exact_mod_cast G
    exact E ((Finsupp.degree_eq_zero_iff e).mp D)
def groundRep:ℂ→ₗ[ℂ]H 0 where
  toFun c:=scalarRep (C c)
  map_add' a b:=by rw [map_add,map_add]
  map_smul' a b:=by
    change scalarRep (C (a*b))=a • scalarRep (C b)
    rw [map_mul,←smul_eq_C_mul,map_smul]
theorem ground_inj:Function.Injective groundRep:=by
  intro a b E
  apply C_injective
  exact scalarRep_injective_hom (constant_harmonic a).1 (constant_harmonic b).1 E
theorem ground_range:LinearMap.range groundRep=layer 0 0:=by
  apply le_antisymm
  · rintro v ⟨c,rfl⟩
    exact (scalarHaar_rep 0 _).mpr ⟨C c,constant_harmonic c,rfl⟩
  · intro v hv
    obtain ⟨f,hf,E⟩:=(scalarHaar_rep 0 v).mp hv
    exact ⟨f.coeff 0,by change scalarRep (C (f.coeff 0))=v;rw [←harmonic_zero_constant hf,E]⟩
theorem ground_rank:Module.finrank ℂ (layer 0 0)=1:=by
  rw [←ground_range,LinearMap.finrank_range_of_inj ground_inj]
  simp
theorem ground_turn (t:ℝ) (v:H 0) (hv:v∈layer 0 0):turn 0 t v=v:=by
  obtain ⟨f,hf,rfl⟩:=(scalarHaar_rep 0 v).mp hv
  rw [harmonic_zero_constant hf,scalarRep_turn,polyRotate_C]
theorem ground_deck_condition {k:ℕ} (hk:0<k) (m:ℤ) {v:H 0}
    (h:v∈layer 0 0) (hn:v≠0):v∈equivariant 0 k m↔(k:ℤ)∣m:=by
  rw [equivariant_mem,ground_turn _ _ h]
  have E:v=phase m (angle k) • v↔(1:ℂ)=phase m (angle k):=by
    conv_lhs => lhs;rw [←one_smul ℂ v]
    rw [←sub_eq_zero,←sub_smul,smul_eq_zero,or_iff_left hn,sub_eq_zero]
  rw [E,←phase_zero_charge (angle k),deck_phase_iff hk]
  simp
theorem untwisted_rank (k:ℕ) (hk:0<k) (m:ℤ):
    Module.finrank ℂ (lens 0 k m)=if (k:ℤ)∣m then 1 else 0:=by
  by_cases E:(k:ℤ)∣m
  · rw [if_pos E]
    have H:lens 0 k m=layer 0 0:=by
      apply le_antisymm inf_le_left
      intro v hv
      by_cases h:v=0
      · rw [h];exact (lens 0 k m).zero_mem
      · exact ⟨hv,(ground_deck_condition hk m hv h).mpr E⟩
    rw [H,ground_rank]
  · rw [if_neg E]
    have H:lens 0 k m=⊥:=by
      apply (Submodule.eq_bot_iff _).mpr
      intro v hv
      by_contra h
      exact E ((ground_deck_condition hk m hv.1 h).mp hv.2)
    rw [H,finrank_bot]
theorem massless_exhaustion {k:ℕ} (hk:0<k) (m:ℤ) (v:H 0)
    (hv:v∈equivariant 0 k m) (he:weakLensEigen k m 0 v) (hn:v≠0):
    (k:ℤ)∣m∧v∈LinearMap.range groundRep:=by
  obtain ⟨n,E,G⟩:=exact_scalar_lens_spectrum k m hk 0 v hv he hn
  have N:n=0:=by
    unfold eigen at E
    have T:(n:ℝ)+6≠0:=by positivity
    exact_mod_cast (mul_eq_zero.mp E.symm).resolve_right T
  subst n
  exact ⟨(ground_deck_condition hk m G.1 hn).mp hv,by rw [ground_range];exact G.1⟩
end D4FluxActualScalarLensGravitonGround
#print axioms AdS4CFT3.D4FluxActualScalarLensGravitonGround.massless_exhaustion
