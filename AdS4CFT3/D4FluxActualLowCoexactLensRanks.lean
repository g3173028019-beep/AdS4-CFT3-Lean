import AdS4CFT3.D4FluxActualCoexactLensLayers
import AdS4CFT3.D4FluxActualLowCoexactChargeArithmetic

/-! # True first lens-space angular ranks for the vector sectors

For the lowest one-form and two-form positive homogeneous
layers the actual Hopf charge support and fixed-charge ranks
are exact. The ordinary deck projection retains precisely
multiples of the level k. Hence the lowest one-form sector
has rank 28 at k=1,2 and rank 16 at every k≥3, as required
for the complex-frame isometry algebra. The lowest coexact
two-form C₃ vector has rank 56 at k=1, rank 8 at k=3 and
zero at every other k≥2. These are actual polynomial Haar
angular ranks; the first two-form mass is 15/4, separate
from the coupled metric vector sector. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualLowCoexactLensRanks
open D4FluxActualCoexactLensLayers (sourceWindow quotientLayer quotient_rank)
open D4FluxActualFiniteChargeSubspaceDecomposition (residues)
open D4FluxActualLowCoexactChargeArithmetic
open D4FluxActualJointChargeRecurrence (jointRank)
set_option maxRecDepth 4000

theorem lowest_one_support (k:ℕ):
    residues (sourceWindow 0 1) k 0=(Finset.Icc (-2:ℤ) 2).filter (fun q=>(k:ℤ)∣q):=by
  simp [sourceWindow,residues]
theorem lowest_two_support (k:ℕ):
    residues (sourceWindow 0 2) k 0=(Finset.Icc (-3:ℤ) 3).filter (fun q=>(k:ℤ)∣q):=by
  simp [sourceWindow,residues]
theorem first_one_rank (k:ℕ) (hk:0 < k):
    Module.finrank ℂ (quotientLayer 0 1 k 0)=16+(if (k:ℤ)∣(2:ℤ) then 12 else 0):=by
  rw [quotient_rank _ _ _ _ hk,lowest_one_support]
  simp only [show (1+1:ℕ)=2 by decide,lowest_oneform_charge]
  rw [Finset.sum_filter]
  have E:Finset.Icc (-2:ℤ) 2={-2,-1,0,1,2}:=by decide
  rw [E]
  by_cases H:(k:ℤ)∣(2:ℤ)
  · have G:(k:ℤ)∣(-2:ℤ):=dvd_neg.mpr H
    simp [H,G]
  · have G:¬(k:ℤ)∣(-2:ℤ):=fun h=>H (dvd_neg.mp h)
    simp [H,G]
theorem first_two_rank (k:ℕ) (hk:0 < k):
    Module.finrank ℂ (quotientLayer 0 2 k 0)=
      (if (k:ℤ)∣(1:ℤ) then 48 else 0)+(if (k:ℤ)∣(3:ℤ) then 8 else 0):=by
  rw [quotient_rank _ _ _ _ hk,lowest_two_support]
  simp only [show (2+1:ℕ)=3 by decide,lowest_twoform_charge]
  rw [Finset.sum_filter]
  have E:Finset.Icc (-3:ℤ) 3={-3,-2,-1,0,1,2,3}:=by decide
  rw [E]
  by_cases H:(k:ℤ)∣(1:ℤ) <;>by_cases G:(k:ℤ)∣(3:ℤ)
  · have H':(k:ℤ)∣(-1:ℤ):=dvd_neg.mpr H
    have G':(k:ℤ)∣(-3:ℤ):=dvd_neg.mpr G
    simp [H,G,H',G']
  · have H':(k:ℤ)∣(-1:ℤ):=dvd_neg.mpr H
    have G':¬(k:ℤ)∣(-3:ℤ):=fun h=>G (dvd_neg.mp h)
    simp [H,G,H',G']
  · have H':¬(k:ℤ)∣(-1:ℤ):=fun h=>H (dvd_neg.mp h)
    have G':(k:ℤ)∣(-3:ℤ):=dvd_neg.mpr G
    simp [H,G,H',G']
  · have H':¬(k:ℤ)∣(-1:ℤ):=fun h=>H (dvd_neg.mp h)
    have G':¬(k:ℤ)∣(-3:ℤ):=fun h=>G (dvd_neg.mp h)
    simp [H,G,H',G']
theorem oneform_k_one:Module.finrank ℂ (quotientLayer 0 1 1 0)=28:=by
  rw [first_one_rank _ (by decide)];decide
theorem oneform_k_two:Module.finrank ℂ (quotientLayer 0 1 2 0)=28:=by
  rw [first_one_rank _ (by decide)];decide
theorem oneform_high (k:ℕ) (hk:3≤k):Module.finrank ℂ (quotientLayer 0 1 k 0)=16:=by
  rw [first_one_rank _ (by omega)]
  have E:¬((k:ℤ)∣(2:ℤ)):=by
    intro h
    have K: (k:ℤ)≤2:=Int.le_of_dvd (by norm_num) h
    omega
  simp [E]
theorem twoform_k_one:Module.finrank ℂ (quotientLayer 0 2 1 0)=56:=by
  rw [first_two_rank _ (by decide)];decide
theorem twoform_k_two:Module.finrank ℂ (quotientLayer 0 2 2 0)=0:=by
  rw [first_two_rank _ (by decide)];decide
theorem twoform_k_three:Module.finrank ℂ (quotientLayer 0 2 3 0)=8:=by
  rw [first_two_rank _ (by decide)];decide
theorem twoform_high (k:ℕ) (hk:4≤k):Module.finrank ℂ (quotientLayer 0 2 k 0)=0:=by
  rw [first_two_rank _ (by omega)]
  have E:¬((k:ℤ)∣(1:ℤ)):=by
    intro h
    have K: (k:ℤ)≤1:=Int.le_of_dvd (by norm_num) h
    omega
  have F:¬((k:ℤ)∣(3:ℤ)):=by
    intro h
    have K: (k:ℤ)≤3:=Int.le_of_dvd (by norm_num) h
    omega
  simp [E,F]
end D4FluxActualLowCoexactLensRanks
#print axioms AdS4CFT3.D4FluxActualLowCoexactLensRanks.oneform_high
#print axioms AdS4CFT3.D4FluxActualLowCoexactLensRanks.twoform_high
