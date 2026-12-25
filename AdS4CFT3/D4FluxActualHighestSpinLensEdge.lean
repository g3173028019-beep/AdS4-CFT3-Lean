import AdS4CFT3.D4FluxActualHighestSpinHaarEquivalence

/-! # Exact genuine highest ordinary spinor edge on every lens quotient

A fixed **continuous** total charge q sector either survives the
deck projection as a whole or is annihilated, according to k | q−m.
Apply the actual field character condition to the newly derived
maximum spinor edge q=n+2. Every retained ordinary negative mode has genuine physical Haar
multiplicity choose(n+3,3).
This includes both the standard and a specified admissible
alternate spin lift. No assumption about the nonlinear
supergravity action is used.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestSpinLensEdge
open D4FluxActualHighestSpinHaarEquivalence (spinTop spinTop_mem exact_top_rank spinChargedSpace)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged)
open D4FluxActualSpinHarmonicDeckRank (selectedField deckField)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualOrdinaryHaarRankFromFischer (WeylHilbert negativeRep negative_inj)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

theorem selected_of_dvd {q m:ℤ} {k:ℕ} (hk:0<k)
    {f:F} (h:totalCharged q f) (H:(k:ℤ)∣q-m):selectedField k m f:=by
  intro c s
  have E:phase (q-fockWeight c s) (angle k)=phase (m-fockWeight c s) (angle k):=by
    apply (deck_phase_iff hk _ _).mpr
    rw [show q-fockWeight c s-(m-fockWeight c s)=q-m by ring]
    exact H
  rw [h (angle k) c s,E]

theorem unselected_zero {q m:ℤ} {k:ℕ} (hk:0<k)
    {f:F} (h:totalCharged q f) (H:selectedField k m f)
    (ne:¬(k:ℤ)∣q-m):f=0:=by
  funext c s
  by_contra N
  have S:= (h (angle k) c s).symm.trans (H c s)
  have Q:phase (q-fockWeight c s) (angle k)=phase (m-fockWeight c s) (angle k):=
    smul_left_injective ℂ (by simpa using N) S
  have W:=(deck_phase_iff hk _ _).mp Q
  rw [show q-fockWeight c s-(m-fockWeight c s)=q-m by ring] at W
  exact ne W

def highestLens (n k:ℕ) (m:ℤ):Submodule ℂ F:=spinTop n⊓deckField k m

theorem highestLens_all_or_zero (n k:ℕ) (hk:0<k) (m:ℤ):
    highestLens n k m=if (k:ℤ)∣(n:ℤ)+2-m then spinTop n else ⊥:=by
  by_cases H:(k:ℤ)∣(n:ℤ)+2-m
  · rw [if_pos H]
    apply le_antisymm inf_le_left
    intro u hu
    exact ⟨hu,selected_of_dvd hk ((spinTop_mem n u).mp hu).2 H⟩
  · rw [if_neg H]
    apply le_antisymm _ bot_le
    intro u hu
    change u=0
    exact unselected_zero hk ((spinTop_mem n u).mp hu.1).2 hu.2 H

theorem exact_highest_lens_rank (n k:ℕ) (hk:0<k) (m:ℤ):
    Module.finrank ℂ (highestLens n k m)=
      if (k:ℤ)∣(n:ℤ)+2-m then (n+3).choose 3 else 0:=by
  rw [highestLens_all_or_zero n k hk m]
  by_cases H:(k:ℤ)∣(n:ℤ)+2-m
  · rw [if_pos H,if_pos H,exact_top_rank]
  · rw [if_neg H,if_neg H,finrank_bot]

def lensInclusion (n k:ℕ) (m:ℤ):highestLens n k m→ₗ[ℂ]MS false n where
  toFun u:=⟨u.val,u.2.1.1⟩
  map_add' u v:=Subtype.ext rfl
  map_smul' a u:=Subtype.ext rfl
def lensHaar (n k:ℕ) (m:ℤ):highestLens n k m→ₗ[ℂ]WeylHilbert:=
  (negativeRep false n).comp (lensInclusion n k m)

theorem lensHaar_inj (n k:ℕ) (m:ℤ):Function.Injective (lensHaar n k m):=by
  intro u v E
  have W:=negative_inj false n E
  apply Subtype.ext
  exact congrArg (fun x:MS false n=>x.val) W

theorem actual_highest_lens_Haar_rank (n k:ℕ) (hk:0<k) (m:ℤ):
    Module.finrank ℂ (LinearMap.range (lensHaar n k m))=
      if (k:ℤ)∣(n:ℤ)+2-m then (n+3).choose 3 else 0:=by
  rw [LinearMap.finrank_range_of_inj (lensHaar_inj n k m),exact_highest_lens_rank n k hk m]


end D4FluxActualHighestSpinLensEdge
#print axioms AdS4CFT3.D4FluxActualHighestSpinLensEdge.actual_highest_lens_Haar_rank
