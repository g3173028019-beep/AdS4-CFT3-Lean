import AdS4CFT3.D4FluxActualTensorCompleteRank
import AdS4CFT3.D4FluxActualClosedFormAllGradeDimension

/-! # Closed round TT rank from the exact differential rank sequence

Combining the actual TT kernel sequence with the true scalar
harmonic polynomial dimension gives
  d_ℓ=(ℓ−1)(ℓ+2)(ℓ+3)^2(ℓ+4)(ℓ+7)/18, ℓ≥2.
The value is the dimension of the genuine Haar weak eigenlayer,
not the dimension of a proposed representation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorRoundMultiplicity
open D4FluxActualTensorHarmonicCoordinates (hdim hdim_formula)
open D4FluxActualTensorCompleteRank (exact_physical_rank)
open D4FluxActualWeakTensorTTCompleteness (physical)
open D4FluxActualClosedFormAllGradeDimension (harmonicPoly harmonic_rank_rat)
open D4FluxActualClosedFormRankRecurrence (harmonicRank)

theorem scalar_poly_rank (n:ℕ):(hdim n:ℚ)=harmonicPoly n:=by
  have E:=harmonic_rank_rat n 0
  simpa [hdim_formula,harmonicRank] using E

theorem round_tensor_rank (n:ℕ):
    (Module.finrank ℂ (physical (n+2)):ℚ)=
      ((n:ℚ)+1)*((n:ℚ)+4)*((n:ℚ)+5)^2*((n:ℚ)+6)*((n:ℚ)+9)/18:=by
  have E:=exact_physical_rank n
  have Q:=congrArg (fun x:ℕ=>(x:ℚ)) E
  push_cast at Q
  rw [scalar_poly_rank,scalar_poly_rank,scalar_poly_rank] at Q
  unfold harmonicPoly at Q
  push_cast at Q
  linarith [show
    (36:ℚ)*(((n:ℚ)+2+1)*((n:ℚ)+2+2)*((n:ℚ)+2+3)^2*((n:ℚ)+2+4)*((n:ℚ)+2+5)/360)-
    8*(((n:ℚ)+1+1)*((n:ℚ)+1+2)*((n:ℚ)+1+3)^2*((n:ℚ)+1+4)*((n:ℚ)+1+5)/360)-
    8*(((n:ℚ)+3+1)*((n:ℚ)+3+2)*((n:ℚ)+3+3)^2*((n:ℚ)+3+4)*((n:ℚ)+3+5)/360)=
      ((n:ℚ)+1)*((n:ℚ)+4)*((n:ℚ)+5)^2*((n:ℚ)+6)*((n:ℚ)+9)/18 by ring]
theorem positive_tensor_rank (n:ℕ):0<Module.finrank ℂ (physical (n+2)):=by
  have E:=round_tensor_rank n
  have H:0<(Module.finrank ℂ (physical (n+2)):ℚ):=by rw [E];positivity
  exact_mod_cast H
end AdS4CFT3.D4FluxActualTensorRoundMultiplicity
#print axioms AdS4CFT3.D4FluxActualTensorRoundMultiplicity.round_tensor_rank
