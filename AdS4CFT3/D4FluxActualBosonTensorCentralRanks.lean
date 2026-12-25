import AdS4CFT3.D4FluxActualBosonFormCentralRanks
import AdS4CFT3.D4FluxActualTensorScalarDeckRank
import AdS4CFT3.D4FluxActualTensorChargedRankFormula

/-! # Exact central lens parity projection of the genuine TT tensor ranks

The actual tensor cyclic rank sequence reduces to shifted
scalar cyclic ranks; on k=1,2 the scalar parity is already
proved from the actual null polynomial support. Both actual
covariant slot weights are odd, so their sum is even. The
explicit shifted residue rank formula therefore retains the
entire true TT harmonic layer if k|ℓ−m, and gives zero
otherwise. This is not a guessed central representation
character: it follows from the actual physical Haar rank
and ordinary tensor differential rank formula.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AdS4CFT3.D4FluxActualBosonTensorCentralRanks
open D4FluxActualTensorHarmonicCoordinates (hdim)
open D4FluxActualTensorCompleteRank (exact_physical_rank)
open D4FluxActualTensorChargedRankSequence (hs)
open D4FluxActualTensorScalarDeckRank (exact_scalar_residue_rank)
open D4FluxActualTensorChargedRankFormula (explicit_TT_lens_rank)
open D4FluxActualScalarLensRanks (actual_scalar_lens_rank)
open D4FluxActualBosonFormCentralRanks (scalar_central)
open D4FluxActualTensorHaarLensSpectrum (lens)
open D4FluxActualWeakTensorTTCompleteness (physical physical_low_zero)

theorem center_div_two {k:ℕ} (hk:0<k) (hK:k≤2):(k:ℤ)∣2:=by
  interval_cases k <;>decide
theorem center_shift {k:ℕ} (hk:0<k) (hK:k≤2) (x a:ℤ):
    ((k:ℤ)∣x+2*a)↔(k:ℤ)∣x:=by
  have D:(k:ℤ)∣2*a:=dvd_mul_of_dvd_left (center_div_two hk hK) _
  constructor
  · intro H
    have E:=dvd_sub H D
    simpa only [add_sub_cancel_right] using E
  · intro H
    exact dvd_add H D
theorem central_hs (n:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    hs n k m=if (k:ℤ)∣(n:ℤ)-m then hdim n else 0:=by
  have E:=exact_scalar_residue_rank n hk m
  rw [←actual_scalar_lens_rank n hk m,scalar_central n hk hK m,
    ←(D4FluxActualBosonAngularRankJoin.scalarEquiv n).finrank_eq] at E
  exact E
theorem central_tensor (ℓ:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    Module.finrank ℂ (lens ℓ k m)=
      if (k:ℤ)∣(ℓ:ℤ)-m then Module.finrank ℂ (physical ℓ) else 0:=by
  by_cases H:ℓ<2
  · have E:=physical_low_zero ℓ H
    rw [show lens ℓ k m=⊥ by unfold lens;rw [E,bot_inf_eq],E,finrank_bot]
    simp
  · obtain ⟨n,rfl⟩:∃n:ℕ,ℓ=n+2:=⟨ℓ-2,by omega⟩
    have E:=explicit_TT_lens_rank n hk m
    simp only [central_hs _ hk hK] at E
    have a:((n+1:ℕ):ℤ)-(m-1)=((n+2:ℕ):ℤ)-m:=by push_cast;ring
    have b:((n+1:ℕ):ℤ)-(m+1)=((n+2:ℕ):ℤ)-m+2*(-1):=by push_cast;ring
    have c:((n+3:ℕ):ℤ)-(m-1)=((n+2:ℕ):ℤ)-m+2*1:=by push_cast;ring
    have d:((n+3:ℕ):ℤ)-(m+1)=((n+2:ℕ):ℤ)-m:=by push_cast;ring
    have e:((n+2:ℕ):ℤ)-(m-2)=((n+2:ℕ):ℤ)-m+2*1:=by ring
    have f:((n+2:ℕ):ℤ)-(m+2)=((n+2:ℕ):ℤ)-m+2*(-1):=by ring
    simp only [a,b,c,d,e,f,center_shift hk hK] at E
    by_cases Q:(k:ℤ)∣((n+2:ℕ):ℤ)-m
    · rw [if_pos Q]
      simp only [if_pos Q] at E
      have R:=exact_physical_rank n
      omega
    · rw [if_neg Q]
      simp only [if_neg Q,mul_zero,add_zero,zero_add] at E
      exact E
end D4FluxActualBosonTensorCentralRanks
#print axioms AdS4CFT3.D4FluxActualBosonTensorCentralRanks.central_tensor
