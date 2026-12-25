import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticIRRegularity
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialHigherRegular
/-!
# Actual strong ordinary static minus-root outer master

The physical minus-root static exponent is strictly greater
than one at every positive finite K. The true selected outer
profile therefore has zero ordinary slope as well as zero
field at the extremal horizon. This is established directly
from the exact normalized power solution (no assumption of
a regular singular analytic expansion). The second ordinary
derivative is only required in the open exterior.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open ExtremeOuter

lemma outer_static_high_power_slope_tip {c l:ℝ} (l1:1<l):
    Tendsto (uD (c:=c) (show 0≤l by linarith)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have l0:0≤l:=by linarith
  have P:Tendsto (fun x:ℝ=>x^(l-1)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt (fun x:ℝ=>x^(l-1)) 0:=Real.continuousAt_rpow_const 0 (l-1) (Or.inr (sub_nonneg.mpr l1.le))
    simpa only [Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt l1))] using
      C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have PC:Tendsto (fun x:ℝ=>((x^(l-1):ℝ):ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt (fun x:ℝ=>(x:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
    have T:=C.tendsto.comp P
    rw [ofReal_zero] at T
    apply T.congr'
    filter_upwards [] with x
    rfl
  have H:=(outerH_tip (c:=c) l0).const_mul (l:ℂ)
  have D:=xD_tip (c:=c) l0
  have W:=PC.mul (H.add D)
  simp only [mul_one,add_zero,zero_mul] at W
  have D0:Tendsto (waveD (c:=c) l0) (𝓝[>](0:ℝ)) (𝓝 0):=W
  simpa only [uD,Function.comp_apply,neg_zero] using (D0.comp distance_tip).neg

lemma outer_static_high_power_slope_zero {c l:ℝ} (l1:1<l):
    uD (c:=c) (show 0≤l by linarith) 1=0:=by
  unfold uD waveD
  rw [sub_self,Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt l1)),Complex.ofReal_zero,zero_mul,neg_zero]

lemma static_high_power_source_slope_cont {c l:ℝ} (l1:1<l):
    ContinuousOn (sourceD (c:=c) (show 0≤l by linarith)) (Icc 0 1):=by
  have C:ContinuousOn (sourceD (c:=c) (show 0≤l by linarith)) (Ico 0 1):=
    (uD_continuous (c:=c) (show 0≤l by linarith)).const_mul _
  have T:= (outer_static_high_power_slope_tip (c:=c) l1).const_mul ((uY (c:=c) (show 0≤l by linarith) 0)⁻¹)
  simp only [mul_zero] at T
  have Z:sourceD (c:=c) (show 0≤l by linarith) 1=0:=by
    unfold sourceD;rw [outer_static_high_power_slope_zero l1,mul_zero]
  apply right_endpoint_filled_cont (F:=sourceD (c:=c) (show 0≤l by linarith)) (G:=sourceD (c:=c) (show 0≤l by linarith))
  · intro u U;rfl
  · rw [Z];exact T
  · exact C

theorem static_extremal_minus_strong (K:ℝ) (K0:0<K):
    let h:0≤lm K:=(lm_pos K0).le
    RegularEF 3 K (rootM 3 K) 0 (sourceY (c:=rootM 3 K) h) (sourceD (c:=rootM 3 K) h)∧
      sourceY (c:=rootM 3 K) h 0=1∧sourceY (c:=rootM 3 K) h 1=0∧
      sourceD (c:=rootM 3 K) h 1=0:=by
  let h:0≤lm K:=(lm_pos K0).le
  let Y:=sourceY (c:=rootM 3 K) h
  let D:=sourceD (c:=rootM 3 K) h
  let P:=sourceP (c:=rootM 3 K) h
  have L:=Polar.Extremal.ext_minus_static_exponent_gt_one K0
  have A:=source_wave h (lm_mass K0)
  have YC:ContinuousOn Y (Icc 0 1):=(uY_continuous h).const_mul _
  have DC:ContinuousOn D (Icc 0 1):=static_high_power_source_slope_cont L
  have Y1:Y 1=0:=by
    unfold Y sourceY
    unfold uY outerY AdS4CFT3.Scalar.Thermal.field
    rw [sub_self,Real.zero_rpow (lm_pos K0).ne',Complex.ofReal_zero,zero_mul,mul_zero]
  have D1:D 1=0:=by unfold D sourceD;rw [outer_static_high_power_slope_zero L,mul_zero]
  refine ⟨⟨YC,DC,?_⟩,inv_mul_cancel₀ (minus_outer_source_ne K0),Y1,D1⟩
  intro u U
  have u0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
  let Z:=((V 3 K (rootM 3 K) u:ℂ)*Y u-(fp 3 u:ℂ)*D u)/(f 3 u:ℂ)
  have T:HasDerivAt (fun x=>P x/(f 3 x:ℂ)) Z u:=by
    apply ((A.equation u U).fun_div (fp_is_deriv 3 u).ofReal_comp u0).congr_deriv
    rw [A.momentum u U]
    unfold Z
    norm_num
    field_simp [u0] <;>ring
  have H:HasDerivAt D Z u:=by
    apply T.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    have f0:(f 3 x:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨X.1.le,X.2⟩).ne'
    rw [A.momentum x X]
    field_simp [f0]
  exact ⟨Z,A.field u U,H,by unfold Z;field_simp [u0] <;>ring⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
