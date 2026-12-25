import AdS4CFT3.D4FluxActualTensorLowestLensRankArithmetic

/-! # Actual lowest TT rank for every large lens and fine fixed charge fixture -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorLowestLensRanks
open D4FluxActualScalarExplicitResidues (allowed charge biformRank)
open D4FluxActualTensorHaarLensSpectrum (lens)
set_option maxRecDepth 3000
set_option maxHeartbeats 120000
theorem large_dvd {k:ℕ} (hk:4<k) {a:ℤ} (h:|a|≤4):
    ((k:ℤ)∣a)↔a=0:=by
  constructor
  · intro E
    have H:(a.natAbs:ℤ)<((k:ℤ).natAbs:ℤ):=by
      simp only [Int.natCast_natAbs,abs_of_nonneg (by positivity:(0:ℤ)≤k)]
      omega
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs E (by exact_mod_cast H)
  · rintro rfl
    exact dvd_zero _
theorem large_allowed {n k:ℕ} (hk:4<k) (m:ℤ) (hm:(n:ℤ)+|m|≤4):
    allowed n k m=(Finset.range (n+1)).filter (fun a=>charge n a=m):=by
  ext a
  simp only [allowed,Finset.mem_filter]
  constructor
  · rintro ⟨ha,D⟩
    have A:a≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have H:|charge n a-m|≤4:=by
      obtain ⟨M1,M2⟩:=abs_le.mp (le_rfl:|m|≤|m|)
      apply abs_le.mpr
      unfold charge
      omega
    exact ⟨ha,sub_eq_zero.mp ((large_dvd hk H).mp D)⟩
  · rintro ⟨ha,rfl⟩
    simp [ha]
def scalarCountLarge (n:ℕ) (m:ℤ):ℕ:=
  ∑a∈(Finset.range (n+1)).filter (fun a=>charge n a=m),biformRank a (n-a)
theorem large_count {n k:ℕ} (hk:4<k) (m:ℤ) (hm:(n:ℤ)+|m|≤4):
    scalarCount n k m=scalarCountLarge n m:=by
  unfold scalarCount scalarCountLarge
  rw [large_allowed hk m hm]
theorem first_rank_large {k:ℕ} (hk:4<k):Module.finrank ℂ (lens 2 k 0)=120:=by
  rw [rank_eval (by omega:0<k) 0]
  unfold expected
  norm_num only [zero_sub,zero_add]
  simp only [large_count (n:=1) hk (-1) (by norm_num),large_count (n:=1) hk 1 (by norm_num),
    large_count (n:=3) hk (-1) (by norm_num),large_count (n:=3) hk 1 (by norm_num),
    large_count (n:=2) hk (-2) (by norm_num),large_count (n:=2) hk 0 (by norm_num),
    large_count (n:=2) hk 2 (by norm_num)]
  decide
theorem first_charge_deck_regression (q:ℤ) (h:q= -4∨q= -2∨q=0∨q=2∨q=4):
    Module.finrank ℂ (lens 2 9 q)=if q=0 then 120 else if q= -2∨q=2 then 70 else 20:=by
  rw [rank_eval (k:=9) (by decide) q]
  rcases h with rfl|rfl|rfl|rfl|rfl <;>decide
end D4FluxActualTensorLowestLensRanks
#print axioms AdS4CFT3.D4FluxActualTensorLowestLensRanks.first_charge_deck_regression
