import AdS4CFT3.D4FluxActualScalarChargeIsolation

/-! # Actual full-circle tensor support and exact fine cyclic isolation -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorChargeIsolation
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P Form actual)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic (h_sum h_smul)
open D4FluxActualTensorHaarHarmonicLayers (scalar_harmonic_embed)
open D4FluxActualScalarLensRanks (scalarWindow harmonic_supported)
open D4FluxActualScalarWeakLensTower (scalar_circle)
open D4FluxActualNullCoframeTransform (nullTensorBasis weight)
open D4FluxActualNullFormBasisCharge (tensorWeight)
open D4FluxActualFormCircleCharacter (circle circle_coeff phase phase_add_charge actual_deck_character angle)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualHaarDeckProjection (phase_reciprocal)
open D4FluxActualTensorHighestHopfCharacter (tensorTurn)
open D4FluxActualTensorNullCoordinates (read write read_formula write_formula read_write write_read)
open D4FluxActualTensorNullHopfCharacter (read_turn)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

theorem weight_abs (i:Axis):|weight i|=1:=by
  unfold weight
  split_ifs <;>norm_num
theorem tensor_isolated {n k:ℕ} {q:ℤ} (hk:0<k) (hklarge:2*(n+2)<k)
    (hq:|q|≤(n:ℤ)+2) {T:Field} (h:tensorHarmonic n T)
    (he:tensorTurn (angle k) T=phase q (angle k) • T):
    ∀t:ℝ,tensorTurn t T=phase q t • T:=by
  have E:=congrArg read he
  rw [read_turn,read_smul] at E
  intro t
  apply (show Function.Injective read from by
    intro U V D
    simpa only [write_read] using congrArg write D)
  rw [read_turn,read_smul]
  funext ij
  let s:ℤ:=weight ij.1+weight ij.2
  have H:phase s (angle k) • polyRotate (angle k) (read T ij)=phase q (angle k) • read T ij:=congrFun E ij
  have S:polyRotate (angle k) (read T ij)=phase (q-s) (angle k) • read T ij:=
    (phase_shift _ _ _ _ _).mp H
  have A:|s|≤2:=by
    unfold s
    have H:=abs_add_le (weight ij.1) (weight ij.2)
    rw [weight_abs,weight_abs] at H
    omega
  have N:|q-s|≤(n:ℤ)+4:=by
    rw [sub_eq_add_neg]
    have G:=abs_add_le q (-s)
    rw [abs_neg] at G
    omega
  have B:(n:ℤ)+|q-s|<(k:ℤ):=by omega
  change phase s t • polyRotate t (read T ij)=phase q t • read T ij
  rw [scalar_isolated hk B (read_harmonic h ij) S,smul_smul,←phase_add_charge,show s+(q-s)=q by omega]
theorem tensor_character_iff_deck {n k:ℕ} {q:ℤ} (hk:0<k) (hklarge:2*(n+2)<k)
    (hq:|q|≤(n:ℤ)+2) {T:Field} (h:tensorHarmonic n T):
    (tensorTurn (angle k) T=phase q (angle k) • T)↔∀t:ℝ,tensorTurn t T=phase q t • T:=
  ⟨tensor_isolated hk hklarge hq h,fun E=>E (angle k)⟩
theorem tensor_character_outside_zero {n:ℕ} {q:ℤ} {T:Field} (h:tensorHarmonic n T)
    (hq:(n:ℤ)+2 < |q|) (he:∀t:ℝ,tensorTurn t T=phase q t • T):T=0:=by
  have R:read T=0:=by
    funext ij
    let s:ℤ:=weight ij.1+weight ij.2
    have A:|s|≤2:=by
      unfold s
      have E:=abs_add_le (weight ij.1) (weight ij.2)
      rw [weight_abs,weight_abs] at E
      omega
    have N:(n:ℤ) < |q-s|:=by
      have E:=abs_add_le (q-s) s
      rw [sub_add_cancel] at E
      omega
    change read T ij=0
    apply scalar_character_outside_zero (read_harmonic h ij) N
    intro t
    have E:=congrArg read (he t)
    rw [read_turn,read_smul] at E
    exact (phase_shift s q t _ _).mp (congrFun E ij)
  have E:=congrArg write R
  rw [write_read] at E
  have Z:write (0:Field)=0:=by
    funext ij
    rcases ij with ⟨i,j⟩
    rw [write_formula]
    simp
  rw [Z] at E
  exact E

end AdS4CFT3.D4FluxActualTensorChargeIsolation
#print axioms AdS4CFT3.D4FluxActualTensorChargeIsolation.tensor_character_iff_deck
