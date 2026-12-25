import AdS4CFT3.WilsonSpectral
import AdS4CFT3.WilsonMatching
/-! # Absolute one-loop Wilson prefactor from the individual AdS₂ spectra
The zero mode, symmetric KK zeta count, positive/negative towers, and the
subtracted integer-frequency determinant are all explicit. No absolute
value of a sample paired determinant is an assumption. -/
noncomputable section
namespace AdS4CFT3.Wilson
open Spectral Filter
open scoped Topology
def indivFactor (b f:ℝ)(k j:ℕ):ℝ:=
  let x:ℝ:=(k:ℝ)*(j+1)/2
  Real.exp ((paired b f x-twiceZero b f)/2)*x^2
def indivCut (b f:ℝ)(k M:ℕ):ℝ:=
  Real.exp ((twiceZero b f/2+(twiceZero b f)*(riemannZeta 0).re)/2)*
    (leadingDet ((k:ℝ)/2))⁻¹*∏j∈Finset.range M,indivFactor b f k j
private theorem one_factor (b f:ℝ){k:ℕ}(hk:2<k)(j:ℕ):
    indivFactor b f k j=(relativeKK k j)⁻¹ := by
  have hkn:3≤k*(j+1):=by nlinarith
  have hk0:0<(k:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hx:(3:ℝ)≤(k:ℝ)*((j:ℝ)+1):=by exact_mod_cast hkn
  have h0:0<((k:ℝ)*((j:ℝ)+1)/2)^2-1:=by nlinarith only [hx,sq_nonneg ((k:ℝ)*((j:ℝ)+1)-3)]
  have hp:=paired_from_individual b f hkn
  push_cast at hp
  dsimp only [indivFactor]
  rw [hp,show (twiceZero b f-2*Real.log (((k:ℝ)*((j:ℝ)+1)/2)^2-1)-twiceZero b f)/2=
    -Real.log (((k:ℝ)*((j:ℝ)+1)/2)^2-1) by ring,Real.exp_neg,Real.exp_log h0]
  rw [kk_pair k hk0 j,mul_inv_rev]
  have hne:((k:ℝ)/2*((j:ℝ)+1))^2≠0:=by positivity
  rw [show (k:ℝ)*((j:ℝ)+1)/2=(k:ℝ)/2*((j:ℝ)+1) by ring,mul_assoc,inv_mul_cancel₀ hne,mul_one]
theorem indiv_cut_eq (b f:ℝ){k:ℕ}(hk:2<k)(M:ℕ):indivCut b f k M=m2LoopCut k M:=by
  have z:(riemannZeta 0).re= -(1/2:ℝ):=by rw [riemannZeta_zero];norm_num
  unfold indivCut m2LoopCut
  rw [z,show (twiceZero b f/2+twiceZero b f* -(1/2))/2=0 by ring,Real.exp_zero,one_mul]
  simp [one_factor b f hk,Finset.prod_inv_distrib,mul_comm]
theorem m2_individual_one_loop (b f:ℝ){k:ℕ}(hk:2<k):
    Tendsto (indivCut b f k) atTop (𝓝 (loopFactor k)):=by
  simpa only [funext (indiv_cut_eq b f hk)] using m2_one_loop (show 2<(k:ℝ) by exact_mod_cast hk)
#print axioms indiv_cut_eq
#print axioms m2_individual_one_loop
end AdS4CFT3.Wilson
