import AdS4CFT3.D4FluxActualTensorChargeIsolation
import AdS4CFT3.D4FluxActualTensorChargedRankFormula

/-! # Individual true full-circle TT Haar eigenspaces

Physical TT Haar coefficients have unique actual homogeneous
TT polynomial representatives. The true bounded Haar Hopf
action and actual polynomial Hopf action intertwine. Thus
the physical full-circle charge q submodule agrees with its
cyclic deck sector for k>2(ℓ+2), and vanishes outside the
actual support |q|≤ℓ+2. The residue rank formula gives the
exact rank of each individual actual full-circle charge.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorPhysicalFixedCharge
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic (h_smul)
open D4FluxActualTensorHaarHarmonicLayers
open D4FluxActualWeakTensorTTCompleteness (physical physical_mem_iff)
open D4FluxActualTensorHaarHopfAction (hTurn hTurn_repr)
open D4FluxActualTensorHaarLensSpectrum (hCircle lens)
open D4FluxActualTensorHopfDifferential (tensor_harmonic_equiv)
open D4FluxActualTensorChargeIsolation
open D4FluxActualTensorHighestHopfCharacter (tensorTurn)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualFormCircleCharacter (phase angle)
open D4FluxActualTensorChargedRankSequence (hs)
open D4FluxActualTensorChargedRankFormula (explicit_TT_lens_rank)

def chargeLayer (n:ℕ) (q:ℤ):Submodule ℂ HT:=
  physical n⊓(⨅t:ℝ,LinearMap.ker ((hTurn t).toLinearMap-phase q t • LinearMap.id))
theorem charge_mem (n:ℕ) (q:ℤ) (v:HT):
    v∈chargeLayer n q↔v∈physical n∧∀t:ℝ,hTurn t v=phase q t • v:=by
  simp [chargeLayer,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
    sub_eq_zero]
theorem tensorRep_harmonic_inj {n:ℕ} {T U:Field} (h:tensorHarmonic n T) (g:tensorHarmonic n U)
    (E:tensorRep T=tensorRep U):T=U:=by
  funext i
  apply scalarRep_injective_hom (h i).1 (g i).1
  exact congrArg (fun v=>coords v i) E
theorem polynomial_character_of_Haar {n:ℕ} {T:Field} (h:tensorHarmonic n T) (q:ℤ) (t:ℝ)
    (E:hTurn t (tensorRep T)=phase q t • tensorRep T):
    tensorTurn t T=phase q t • T:=by
  apply tensorRep_harmonic_inj (tensor_harmonic_equiv t h) (fun i=>h_smul _ (h i))
  change tensorRep (tensorTurn t T)=tensorRep (phase q t • T)
  rwa [←hTurn_repr,map_smul]
theorem physical_charge_deck_eq (n k:ℕ) (q:ℤ) (hk:0<k) (hK:2*(n+2)<k) (hq:|q|≤(n:ℤ)+2):
    chargeLayer n q=lens n k q:=by
  apply le_antisymm
  · intro v hv
    obtain ⟨H,E⟩:=(charge_mem n q v).mp hv
    exact ⟨H,(fixed_character _ _ _ _).mpr (E (angle k))⟩
  · intro v hv
    refine (charge_mem n q v).mpr ⟨hv.1,?_⟩
    obtain ⟨T,hT,E⟩:=(physical_mem_iff _ _).mp hv.1
    have D:hTurn (angle k) (tensorRep T)=phase q (angle k) • tensorRep T:=by
      rw [E]
      exact (fixed_character _ _ _ _).mp hv.2
    have F:=tensor_isolated hk hK hq hT.1 (polynomial_character_of_Haar hT.1 q (angle k) D)
    intro t
    rw [←E,hTurn_repr,F t,map_smul]
theorem physical_charge_outside (n:ℕ) (q:ℤ) (hq:(n:ℤ)+2 < |q|):chargeLayer n q=⊥:=by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨H,E⟩:=(charge_mem n q v).mp hv
  obtain ⟨T,hT,rfl⟩:=(physical_mem_iff _ _).mp H
  rw [tensor_character_outside_zero hT.1 hq (fun t=>polynomial_character_of_Haar hT.1 q t (E t)),map_zero]
def isolationLevel (n:ℕ):ℕ:=2*(n+2)+1
theorem exact_full_charge_rank (n:ℕ) (q:ℤ) (hq:|q|≤((n+2:ℕ):ℤ)+2):
    let k:=isolationLevel (n+2)
    Module.finrank ℂ (chargeLayer (n+2) q)+
      4*hs (n+1) k (q-1)+4*hs (n+1) k (q+1)+
      4*hs (n+3) k (q-1)+4*hs (n+3) k (q+1)=
      10*hs (n+2) k (q-2)+16*hs (n+2) k q+10*hs (n+2) k (q+2):=by
  dsimp
  rw [physical_charge_deck_eq (n+2) (isolationLevel (n+2)) q (by unfold isolationLevel;omega)
    (by unfold isolationLevel;omega) (hq)]
  exact explicit_TT_lens_rank n (by unfold isolationLevel;omega) q
theorem outside_rank_zero (n:ℕ) (q:ℤ) (h:(n:ℤ)+2 < |q|):
    Module.finrank ℂ (chargeLayer n q)=0:=by rw [physical_charge_outside n q h,finrank_bot]
end D4FluxActualTensorPhysicalFixedCharge
#print axioms AdS4CFT3.D4FluxActualTensorPhysicalFixedCharge.exact_full_charge_rank
