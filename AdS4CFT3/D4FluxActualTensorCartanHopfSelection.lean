import AdS4CFT3.D4FluxActualTensorCartanCharacter
import AdS4CFT3.D4FluxActualCartanScalarLensHaarRank

/-! # Actual tensor full-Cartan charge adds to genuine Hopf charge

In the actual null slot expansion, the sum of the four
orbital charges equals the genuine scalar Hopf weight.
The sum of the four weights of each true covector equals
its genuine Hopf slot weight. Thus the actual tensor
continuous four-character gives its total true Hopf
circle character and exact twisted lens selection. This
uses the original real two-slot geometric action, not a
hypothesized modulo-k weight label.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanHopfSelection
open D4FluxActualTensorCartanCharacter (geometricTensorCartan true_tensor_Cartan_character)
open D4FluxActualTensorCartanPlaneAction (tensorWeight coeffNull)
open D4FluxActualCartanScalarLensHaarRank (orbit_sum_is_Hopf)
open D4FluxActualTensorNullCoordinates (read write write_read)
open D4FluxActualTensorNullHopfCharacter (read_turn)
open D4FluxActualTensorChargeIsolation (read_smul)
open D4FluxActualTensorHighestHopfCharacter (tensorTurn)
open D4FluxActualNullCoframeTransform (weight polynomialInverse)
open D4FluxActualFockPlaneWeights (slotPlaneWeight slot_plane_sum)
open D4FluxActualSpinDeckDiracCovariance (same_sign)
open D4FluxActualNullScalarCartanProjection (orbitWeight)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualScalarChargeCubicDictionary (exact_actual_charge)
open D4FluxActualScalarCubicHopfSelection (Charged)
open D4FluxActualFormCircleCharacter (phase phase_add_charge angle deck_phase_iff)
open D4FluxActualTensorPolynomialTT (Field)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem tensor_weight_sum (e:Axis→₀ℕ) (ij:Axis×Axis):
    (∑a:Fin 4,tensorWeight a ij e)=polynomialWeight e+weight ij.1+weight ij.2:=by
  unfold tensorWeight
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,slot_plane_sum,slot_plane_sum,same_sign,same_sign]
  exact congrArg (fun z:ℤ=>z+weight ij.1+weight ij.2) (orbit_sum_is_Hopf e)

theorem actual_slot_Hopf_character {q:Fin 4→ℤ} {T:Field} (E:geometricTensorCartan q T) (ij:Axis×Axis):
    Charged ((∑a:Fin 4,q a)-(weight ij.1+weight ij.2)) (read T ij):=by
  apply (exact_actual_charge _ _).mpr
  intro e N
  have H:∀a:Fin 4,tensorWeight a ij e=q a:=(true_tensor_Cartan_character _ _).mp E ij e N
  have W:=tensor_weight_sum e ij
  simp only [H] at W
  omega

theorem tensor_total_Hopf_character {q:Fin 4→ℤ} {T:Field} (E:geometricTensorCartan q T) (t:ℝ):
    tensorTurn t T=phase (∑a:Fin 4,q a) t • T:=by
  apply (show Function.Injective read from by
    intro U V H
    simpa only [write_read] using congrArg write H)
  rw [read_turn,read_smul]
  funext ij
  rw [actual_slot_Hopf_character E ij t,smul_smul,←phase_add_charge]
  congr 2
  ring

theorem true_tensor_lens_character {q:Fin 4→ℤ} {T:Field} (E:geometricTensorCartan q T)
    (Z:T≠0) {k:ℕ} (hk:0<k) (m:ℤ):
    tensorTurn (angle k) T=phase m (angle k) • T↔(k:ℤ)∣(∑a:Fin 4,q a)-m:=by
  rw [tensor_total_Hopf_character E,←deck_phase_iff hk]
  constructor
  · intro H
    exact smul_left_injective ℂ Z H
  · intro H;rw [H]

end D4FluxActualTensorCartanHopfSelection
#print axioms AdS4CFT3.D4FluxActualTensorCartanHopfSelection.true_tensor_lens_character
