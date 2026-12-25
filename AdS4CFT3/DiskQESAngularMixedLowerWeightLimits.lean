import AdS4CFT3.DiskQESAngularMixedLowerAxis

/-!
# True weighted integrability of lower mixed ordinary angular channels

For a regular mixed triple with total positive frequency T, any
lower ordinary output mode q=|±n±m±k|>1 has T-q at least four
if the three incoming integer modes are each at least two. Its
actual source has B_T/(1-t²)² times a rational numerator continuous
at the axis. Dividing by the singular output branch therefore
produces the exact finite ratio
 (1-t)^((T-q)/2-2)/(1+t)^((T-q)/2+2).
This controls actual mixed-mode generated weights without a
compact-support approximation. Output q=0,1 need the separate
radial and exceptional dipole normalization.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem B_ratio_lower (q N : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    B N t/B q t=(B ((N-q)/2) t)^2 := by
  have V:0<B q t:=rpow_pos_of_pos (pos T.1.le T.2) _
  have H:B N t=B q t*B (N-q) t:=by
    rw [←regular_B_add q (N-q) T,show q+(N-q)=N by ring]
  rw [H]
  have A: B (N-q) t=(B ((N-q)/2) t)^2:=by
    unfold B
    rw [←rpow_two,←rpow_mul (pos T.1.le T.2).le]
    congr 1;ring
  rw [A]
  field_simp [V.ne']

theorem lower_source_branch_weight_exact {q N : ℝ} (Q : 1<q)
    (F : ℝ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    anchorMode q t*(F t*B N t/(axisGap t)^2)=
      F t*((1+q*t)*(B q t)^2-(1-q*t))/wr q*axialSquareRatio ((N-q)/2) t ∧
    U q t*(F t*B N t/(axisGap t)^2)=
      F t*(1+q*t)*(B q t)^2*axialSquareRatio ((N-q)/2) t := by
  have V:0<B q t:=rpow_pos_of_pos (pos T.1.le T.2) _
  have D:axisGap t≠0:=(gap T.1.le T.2).ne'
  have H:B N t=B q t*(B ((N-q)/2) t)^2:=by
    have E:=B_ratio_lower q N T
    exact ((div_eq_iff V.ne').mp E).trans (mul_comm _ _)
  rw [H,←axial_square_ratio_identity ((N-q)/2) T]
  unfold anchorMode U;rw [reciprocal_power q T]
  constructor <;>field_simp [V.ne',D,(wr_pos Q).ne'] <;>ring

theorem lower_source_branch_axis_limits {q N : ℝ} (Q : 1<q) (N4 : q+4≤N)
    {F : ℝ→ℝ} (C : ContinuousAt F 1):
    (∃L:ℝ,Tendsto (fun t=>anchorMode q t*(F t*B N t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
    (∃L:ℝ,Tendsto (fun t=>U q t*(F t*B N t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  let f:=fun t:ℝ=>F t*((1+q*t)*(B q t)^2-(1-q*t))/wr q*axialSquareRatio ((N-q)/2) t
  let g:=fun t:ℝ=>F t*(1+q*t)*(B q t)^2*axialSquareRatio ((N-q)/2) t
  have V:=B_axis_continuous (show 0<q by linarith only [Q])
  have A:=axial_square_ratio_continuous (show 2≤(N-q)/2 by linarith only [N4])
  have H:ContinuousAt f 1:=by unfold f;fun_prop
  have K:ContinuousAt g 1:=by unfold g;fun_prop
  constructor
  · refine ⟨f 1,?_⟩
    apply (H.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
    exact (lower_source_branch_weight_exact Q F T).1.symm
  · refine ⟨g 1,?_⟩
    apply (K.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
    exact (lower_source_branch_weight_exact Q F T).2.symm

theorem mixed_lower_frequency_gap {n m k : ℝ} (N : 2≤n) (M : 2≤m) (K : 2≤k):
    |n+m-k|+4≤n+m+k ∧ |n-m+k|+4≤n+m+k ∧ |n-m-k|+4≤n+m+k := by
  constructor
  · apply (le_sub_iff_add_le).mp
    rw [abs_le];constructor <;>linarith only [N,M,K]
  constructor
  · apply (le_sub_iff_add_le).mp
    rw [abs_le];constructor <;>linarith only [N,M,K]
  · apply (le_sub_iff_add_le).mp
    rw [abs_le];constructor <;>linarith only [N,M,K]

#print axioms lower_source_branch_axis_limits
#print axioms mixed_lower_frequency_gap
end AdS4CFT3.DiskQES.Angular
