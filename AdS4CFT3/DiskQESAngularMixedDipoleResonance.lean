import AdS4CFT3.DiskQESAngularMixedExceptionalLowerWeights
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Lower mixed resonance when an opposing incoming mode is a dipole

For incoming n_i>=2 the lower-mode frequency gap T-q>=4 controlled
the ordinary singular branch. If an opposing incoming mode is one,
the borderline gap can be two. The exact lower source numerators
have a further axial zero: always for the sum-minus channel,
for the difference-plus channel when m=1, and for the
difference-minus channel when n=1. Their true ratio to the
physical axis gap therefore has a finite derivative limit.
This removes the apparent borderline singularity without
forbidding physical dipole mixing.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem mixed_sum_minus_factor_axis_zero (n m k : ℝ):mixedSumMinusFactor n m k 1=0 := by
  unfold mixedSumMinusFactor axisGap;norm_num

theorem mixed_alt_plus_dipole_axis_zero (n k : ℝ):mixedAltPlusFactor n 1 k 1=0 := by
  unfold mixedAltPlusFactor mixedAltFJet mixedAltG mixedAltF mixedAxisPlusPoly mixedAxisPlusPolyJet axisGap
  norm_num;ring

theorem mixed_alt_minus_dipole_axis_zero (m k : ℝ):mixedAltMinusFactor 1 m k 1=0 := by
  unfold mixedAltMinusFactor mixedAltFJet mixedAltG mixedAltF mixedAxisPlusPoly mixedAxisPlusPolyJet axisGap
  norm_num;ring

theorem mixed_lower_factor_axis_diff (n m k : ℝ):
    DifferentiableAt ℝ (mixedAltPlusFactor n m k) 1 ∧
      DifferentiableAt ℝ (mixedAltMinusFactor n m k) 1 ∧
      DifferentiableAt ℝ (mixedSumMinusFactor n m k) 1 := by
  unfold mixedAltPlusFactor mixedAltMinusFactor mixedSumMinusFactor mixedAltFJet mixedAltF mixedAltG
    mixedAxisPlusPoly mixedAxisPlusPolyJet mixedAxisF mixedAxisJet mixedSumG mixedAxisPoly axisGap
  exact ⟨by fun_prop (disch:=norm_num),by fun_prop (disch:=norm_num),by fun_prop (disch:=norm_num)⟩

theorem smooth_vanishing_axis_gap_limit {F : ℝ→ℝ} (D : DifferentiableAt ℝ F 1) (Z : F 1=0):
    Tendsto (fun t=>F t/axisGap t) (𝓝[<] (1:ℝ)) (𝓝 (-deriv F 1/2)) := by
  have A:=(hasDerivAt_iff_tendsto_slope_left_right.mp D.hasDerivAt).1
  have X:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun t:ℝ=>1+t) (𝓝[<] (1:ℝ)) (𝓝 2):=by
    have H:Tendsto (fun _ :ℝ=>(1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_const_nhds
    have L:=H.add X;norm_num at L;exact L
  have H:=A.neg.div B (by norm_num)
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  change -(_root_.slope F 1 t)/(1+t)=F t/axisGap t
  rw [slope_fun_def_field,Z]; simp only [sub_zero]
  unfold axisGap
  field_simp [sub_ne_zero.mpr T.2.ne,(gap T.1.le T.2).ne',show 1+t≠0 by linarith only [T.1]] <;>ring

theorem B_resonance_ratio (q : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    B (q+2) t= B q t*(1-t)/(1+t) := by
  rw [regular_B_add q 2 T]
  have E:B 2 t=ratio t:=by unfold B;norm_num
  rw [E];unfold ratio;ring

theorem resonant_lower_ordinary_weights {q : ℝ} (Q : 1<q) (F : ℝ→ℝ)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    anchorMode q t*(F t*B (q+2) t/(axisGap t)^2)=
      (F t/axisGap t)*((1+q*t)*(B q t)^2-(1-q*t))/wr q/(1+t)^2 ∧
    U q t*(F t*B (q+2) t/(axisGap t)^2)=
      (F t/axisGap t)*(1+q*t)*(B q t)^2/(1+t)^2 := by
  have V:0<B q t:=rpow_pos_of_pos (pos T.1.le T.2) _
  rw [B_resonance_ratio q T]
  unfold anchorMode U axisGap
  rw [reciprocal_power q T]
  constructor <;>field_simp [V.ne',(wr_pos Q).ne',(gap T.1.le T.2).ne',show 1+t≠0 by linarith only [T.1]] <;>ring

theorem resonant_lower_ordinary_axis_limits {q : ℝ} (Q : 1<q) {F : ℝ→ℝ}
    (D : DifferentiableAt ℝ F 1) (Z : F 1=0):
    (∃L:ℝ,Tendsto (fun t=>anchorMode q t*(F t*B (q+2) t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
    (∃L:ℝ,Tendsto (fun t=>U q t*(F t*B (q+2) t/(axisGap t)^2)) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  have A:=smooth_vanishing_axis_gap_limit D Z
  have V:=B_axis_continuous (show 0<q by linarith only [Q])
  have C:ContinuousAt (fun t:ℝ=>((1+q*t)*(B q t)^2-(1-q*t))/wr q) 1:=by fun_prop
  have E:ContinuousAt (fun t:ℝ=>(1+q*t)*(B q t)^2) 1:=by fun_prop
  have H:ContinuousAt (fun t:ℝ=>(1+t)^2) 1:=by fun_prop
  have D0:=H.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  constructor
  · refine ⟨_, ((A.mul (C.continuousWithinAt.tendsto (s:=Iio (1:ℝ)))).div D0 (by norm_num)).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
    change (F t/axisGap t)*(((1+q*t)*(B q t)^2-(1-q*t))/wr q)/(1+t)^2=_
    rw [(resonant_lower_ordinary_weights Q F T).1];ring
  · refine ⟨_, ((A.mul (E.continuousWithinAt.tendsto (s:=Iio (1:ℝ)))).div D0 (by norm_num)).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
    change (F t/axisGap t)*((1+q*t)*(B q t)^2)/(1+t)^2=_
    rw [(resonant_lower_ordinary_weights Q F T).2];ring

#print axioms mixed_alt_plus_dipole_axis_zero
#print axioms mixed_alt_minus_dipole_axis_zero
#print axioms resonant_lower_ordinary_axis_limits
end AdS4CFT3.DiskQES.Angular
