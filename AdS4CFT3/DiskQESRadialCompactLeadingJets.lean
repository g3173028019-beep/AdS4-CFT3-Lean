import AdS4CFT3.DiskQESAngularPositiveLeadingMode

/-!
# The zero-frequency compact-interior leading entropy response

For the radial leading physical Green response, the regular
center condition is a zero current, not a zero height.
The compact-interior entropy force makes the actual center
exterior exactly constant with zero slope. Its rim has the
same physical t³ anchoring and slope jet as the nonzero modes,
with amplitude given by the full radial source integral.
This is the zero-frequency leading branch required for mixing
radial and nonradial incoming entropy forces.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem radial_compact_leading_physical {j : ℝ→ℝ} (J : InteriorSource j):
    MixedPhysicalModeResponse 0 j (displacement j) := by
  have A:MixedModeResponse 0 j (displacement j):=by
    refine ⟨radial_displacement_C2 J.continuous,?_⟩
    intro t T;norm_num;exact sourced_equation J.continuous T.1
  refine ⟨A,(displacement_regular J.continuous).continuousOn,
    (displacement_regular J.continuous).measurable,radial_mixed_uniform_cubic J.continuous,?_⟩
  simpa only [Nat.cast_zero,radialMixedR,radialMixedA] using radial_mixed_measured_energy J.continuous

theorem radial_compact_axis_slope_zero {j : ℝ→ℝ} (J : InteriorSource j):
    ∀ᶠ t in 𝓝[<] (1:ℝ),deriv (displacement j) t=0 := by
  have N:(1:ℝ)∉tsupport j:=fun H=>lt_irrefl _ (J.support H).2
  have E:∀ᶠ t in 𝓝 (1:ℝ),tailSource j t=0:=by
    simpa only [tailSource,one_mul] using tail_integral_zero N (fun _=>1)
  filter_upwards [E.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t W T
  have Q:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  rw [(displacement_d J.continuous t).deriv]
  exact (mul_eq_zero.mp ((radial_current T.1 j).trans (by rw [W,neg_zero]))).resolve_left Q.ne'

theorem radial_compact_rim_first_jet {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t=>deriv (displacement j) t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (-tailMean j 0)) := by
  have A:ContinuousAt (fun t:ℝ=>1+t) 0:=by fun_prop
  have B:=A.continuousWithinAt.tendsto (s:=Ioi (0:ℝ));rw [add_zero] at B
  have H:=((mean_regular J.continuous).continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))).neg
  have M:=H.div B one_ne_zero;rw [div_one] at M
  apply M.congr'
  filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
  change -tailMean j t/(1+t)=deriv (displacement j) t/t^2
  rw [(displacement_d J.continuous t).deriv]
  unfold slope regularKernel
  rw [max_eq_right T.le];field_simp [T.ne',show 1+t≠0 by linarith only [T] ] <;>ring

theorem radial_compact_rim_height_jet {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t=>displacement j t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (-tailMean j 0/3)) := by
  have H:=(radial_compact_rim_first_jet J).div_const 3
  have V:Tendsto (fun t:ℝ=>deriv (displacement j) t/(3*t^2)) (𝓝[>] (0:ℝ)) (𝓝 (-tailMean j 0/3)):=by
    apply H.congr;intro t;ring
  have G:Continuous (fun t:ℝ=>t^3):=by fun_prop
  have G0:=G.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ));norm_num at G0
  have U: Tendsto (displacement j) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [anchored] using (displacement_regular J.continuous).continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num)
    (fun t T=>(displacement_d J.continuous t).differentiableAt.hasDerivAt) _ _ U G0 V
  · intro t T;convert (hasDerivAt_id' t).fun_pow 3 using 1 <;>norm_num
  · intro t T;exact mul_ne_zero (by norm_num) (pow_ne_zero _ T.1.ne')

theorem radial_compact_second_formula {j : ℝ→ℝ} (J : InteriorSource j) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    deriv (deriv (displacement j)) t/t=
      (t*j t+2*(deriv (displacement j) t/t^2))/(1-t^2) := by
  have H:=((jacobi_radial_weight_d T).fun_mul (radial_displacement_C2 J.continuous t T).2.hasDerivAt).unique
    (sourced_equation J.continuous T.1)
  unfold Renyi.Disk.p at H
  field_simp [T.1.ne',(Renyi.Disk.gap T.1.le T.2).ne'] at H ⊢
  linear_combination H

theorem radial_compact_rim_second_jet {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t=>deriv (deriv (displacement j)) t/t) (𝓝[>] (0:ℝ)) (𝓝 (2*(-tailMean j 0))) := by
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:=J.continuous.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  have G:Continuous (fun t:ℝ=>1-t^2):=by fun_prop
  have D:=G.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ));norm_num at D
  have H:=((X.mul C).add ((radial_compact_rim_first_jet J).const_mul 2)).div D one_ne_zero
  norm_num only [zero_mul,zero_add,div_one] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  exact (radial_compact_second_formula J T).symm

theorem radial_compact_axis_exterior_constant {j : ℝ→ℝ} (J : InteriorSource j):
    ∀ᶠ t in 𝓝[<] (1:ℝ),displacement j t=displacement j 1 ∧ deriv (displacement j) t=0 := by
  obtain ⟨a,A,B⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (radial_compact_axis_slope_zero J)
  filter_upwards [Ioo_mem_nhdsLT A] with t T
  refine ⟨?_,B T⟩
  have E:displacement j 1-displacement j t=0:=by
    have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.2.le
      ((displacement_regular J.continuous).continuousOn (s:=Icc t 1))
      (fun x X=>by
        have H:=B ⟨T.1.trans X.1,X.2⟩
        exact ((displacement_d J.continuous x).differentiableAt.hasDerivAt).congr_deriv H)
      ((continuous_const (y:=(0:ℝ))).intervalIntegrable t 1)
    simpa using F.symm
  exact (sub_eq_zero.mp E).symm

#print axioms radial_compact_rim_second_jet
#print axioms radial_compact_axis_exterior_constant
#print axioms radial_compact_leading_physical
#print axioms radial_compact_axis_slope_zero
#print axioms radial_compact_rim_height_jet
end AdS4CFT3.DiskQES.Angular
