import AdS4CFT3.D4FluxActualOneFormCartanPhysicalContinuousRank
import AdS4CFT3.D4FluxActualOneFormCartanTotalHopf
import AdS4CFT3.D4FluxActualCoexactLensCompletion

/-! # Original actual coexact one-form continuous Cartan lens multiplicity

The original coexact grade-one Haar mode has a faithful
actual transverse polynomial vector representative. Its
four continuous Haar geometric characters give the
corresponding original vector characters, hence the
genuine original exterior-form total Hopf phase Σq.
The actual original lens eigenspace intersection is all
or zero according to this total continuous charge. Its
rank is the already checked physical one-form fine
Cartan rank.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormCartanLensRank
open D4FluxActualOneFormCartanPhysicalContinuousRank
  (physicalOneContinuous actual_one_continuous_mem actual_one_continuous_rank)
open D4FluxActualOneFormCartanHaarEquiv (physicalOneEquiv original_oneHaar_plane)
open D4FluxActualOneFormCartanExplicitRank (oneStableMultiplicity)
open D4FluxActualOneFormCartanTotalHopf (actual_oneForm_total_Hopf)
open D4FluxActualVectorCartanNormalSection (Transverse transverseFour)
open D4FluxActualVectorSpinCoexactBridge (vectorForm form_degree)
open D4FluxActualOneFormHaarPlaneAction (oneHaarTurn)
open D4FluxActualCoexactFormLayers (coexactLayer)
open D4FluxActualCoexactLensLayers (quotientLayer)
open D4FluxActualCoexactLensCompletion (lens_layer_intersection)
open D4FluxActualHaarFormCircleAction (turn turn_restrict)
open D4FluxActualHaarDeckProjection (equivariant_mem)
open D4FluxActualHaarFormHilbertRestriction (H restrict)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

theorem original_Haar_one_total_Hopf {n:ℕ} {q:Fin 4→ℤ} {u:H 1}
    (E:u∈physicalOneContinuous n q) (t:ℝ):
    turn 1 t u=phase (∑a:Fin 4,q a) t • u:=by
  have H:=(actual_one_continuous_mem _ _ _).mp E
  let v:Transverse n:=(physicalOneEquiv n).symm ⟨u,H.1⟩
  have R:(physicalOneEquiv n v).val=u:=congrArg Subtype.val ((physicalOneEquiv n).apply_symm_apply ⟨u,H.1⟩)
  have G:∀a:Fin 4,∀s:ℝ,vectorPlaneTurn a s v.val.val.val=phase (q a) s • v.val.val.val:=by
    intro a s
    have D:((transverseFour n).plane a).turn s v=phase (q a) s • v:=by
      apply (physicalOneEquiv n).injective
      apply Subtype.ext
      rw [original_oneHaar_plane,LinearEquiv.map_smul]
      change oneHaarTurn a s (physicalOneEquiv n v).val=phase (q a) s • (physicalOneEquiv n v).val
      rw [R]
      exact H.2 a s
    exact congrArg (fun w:Transverse n=>w.val.val.val) D
  rw [←R]
  change turn 1 t (restrict 1 (vectorForm v.val.val.val))=phase (∑a:Fin 4,q a) t • restrict 1 (vectorForm v.val.val.val)
  rw [turn_restrict 1 t (form_degree _),actual_oneForm_total_Hopf G t,map_smul]

def cartanOneLens (n k:ℕ) (m:ℤ) (q:Fin 4→ℤ):Submodule ℂ (H 1):=
  physicalOneContinuous n q⊓quotientLayer n 1 k m

theorem actual_one_cartan_lens_all_or_none (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ) (q:Fin 4→ℤ):
    cartanOneLens n k m q=if (k:ℤ)∣(∑a:Fin 4,q a)-m then physicalOneContinuous n q else ⊥:=by
  classical
  by_cases Z:(k:ℤ)∣(∑a:Fin 4,q a)-m
  · rw [if_pos Z]
    apply le_antisymm inf_le_left
    intro u E
    refine ⟨E,?_⟩
    rw [lens_layer_intersection]
    refine ⟨((actual_one_continuous_mem _ _ _).mp E).1,?_⟩
    apply (equivariant_mem _ _ _ _).mpr
    rw [original_Haar_one_total_Hopf E,(deck_phase_iff hk _ _).mpr Z]
  · rw [if_neg Z]
    apply le_antisymm _ bot_le
    intro u E
    change u=0
    by_contra N
    have F:=original_Haar_one_total_Hopf E.1 (angle k)
    have G:u∈quotientLayer n 1 k m:=E.2
    rw [lens_layer_intersection] at G
    have P:=(equivariant_mem _ _ _ _).mp G.2
    exact Z ((deck_phase_iff hk _ _).mp (smul_left_injective ℂ N (F.symm.trans P)))

theorem actual_one_cartan_lens_rank (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ) (q:Fin 4→ℤ):
    Module.finrank ℂ (cartanOneLens n k m q)=
      if (k:ℤ)∣(∑a:Fin 4,q a)-m then oneStableMultiplicity n q else 0:=by
  classical
  by_cases Z:(k:ℤ)∣(∑a:Fin 4,q a)-m
  · rw [actual_one_cartan_lens_all_or_none n hk,if_pos Z,if_pos Z]
    exact actual_one_continuous_rank n q
  · rw [actual_one_cartan_lens_all_or_none n hk,if_neg Z,if_neg Z,finrank_bot]

end D4FluxActualOneFormCartanLensRank
#print axioms AdS4CFT3.D4FluxActualOneFormCartanLensRank.actual_one_cartan_lens_rank
