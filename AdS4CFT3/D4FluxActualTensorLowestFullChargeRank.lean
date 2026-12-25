import AdS4CFT3.D4FluxActualTensorPhysicalFixedCharge
import AdS4CFT3.D4FluxActualTensorLowestLensRanks

/-! # Exact entire lowest physical full-circle TT charge distribution

Use the true high-k geometric isolation of individual full
circle eigenspaces, not a residue count mistaken for a
charge label. The actual lowest TT Haar layer has circle
charges q=−4,−2,0,2,4 with multiplicities 20,70,120,70,20.
Odd and out-of-window full-circle eigenspaces vanish.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorLowestFullChargeRank
open D4FluxActualTensorPhysicalFixedCharge (chargeLayer physical_charge_deck_eq outside_rank_zero)
open D4FluxActualTensorLowestLensRanks (rank_eval)
open D4FluxActualTensorHaarLensSpectrum (lens)
set_option maxRecDepth 3000

theorem exact_first_charge (q:ℤ):
    Module.finrank ℂ (chargeLayer 2 q)=
      if q=0 then 120 else if q=2∨q= -2 then 70 else if q=4∨q= -4 then 20 else 0:=by
  by_cases H:|q|≤(4:ℤ)
  · rw [physical_charge_deck_eq 2 9 q (by decide) (by decide) (by simpa using H),
      rank_eval (k:=9) (by decide) q]
    obtain ⟨L,U⟩:=abs_le.mp H
    interval_cases q <;>decide
  · rw [outside_rank_zero 2 q (by omega)]
    have A:q≠0:=by intro E;subst q;norm_num at H
    have B:¬(q=2∨q= -2):=by rintro (rfl|rfl) <;>norm_num at H
    have C:¬(q=4∨q= -4):=by rintro (rfl|rfl) <;>norm_num at H
    simp [A,B,C]
end D4FluxActualTensorLowestFullChargeRank
#print axioms AdS4CFT3.D4FluxActualTensorLowestFullChargeRank.exact_first_charge
