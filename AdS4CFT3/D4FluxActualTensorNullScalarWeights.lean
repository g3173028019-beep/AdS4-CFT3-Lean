import AdS4CFT3.D4FluxActualTensorNullHopfCharacter
import AdS4CFT3.D4FluxActualScalarLensRanks

/-! # Null-coframe harmonic stability and exact scalar character shifts -/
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
open D4FluxActualTensorNullCoordinates (read write read_formula read_write write_read)
open D4FluxActualTensorNullHopfCharacter (read_turn)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

theorem phase_shift {E:Type*} [AddCommGroup E] [Module ℂ E] (r m:ℤ) (t:ℝ) (x y:E):
    phase r t • x=phase m t • y↔x=phase (m-r) t • y:=by
  constructor
  · intro h
    have H:=congrArg (fun v:E=>phase (-r) t • v) h
    rw [smul_smul,phase_reciprocal,one_smul,smul_smul,←phase_add_charge,show -r+m=m-r by omega] at H
    exact H
  · intro h
    rw [h,smul_smul,←phase_add_charge,show r+(m-r)=m by omega]

theorem read_harmonic {n:ℕ} {T:Field} (h:tensorHarmonic n T):tensorHarmonic n (read T):=by
  rintro ⟨i,j⟩
  rw [read_formula]
  apply h_sum;intro a _
  apply h_sum;intro b _
  rw [←smul_eq_C_mul]
  exact h_smul _ (h (a,b))
theorem read_smul (a:ℂ) (T:Field):read (a • T)=a • read T:=by
  funext ij
  rcases ij with ⟨i,j⟩
  simp only [read_formula,Pi.smul_apply,mul_smul_comm,←Finset.smul_sum]
end AdS4CFT3.D4FluxActualTensorChargeIsolation
#print axioms AdS4CFT3.D4FluxActualTensorChargeIsolation.phase_shift
