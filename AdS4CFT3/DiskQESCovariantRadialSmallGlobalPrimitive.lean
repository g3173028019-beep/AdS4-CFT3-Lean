import AdS4CFT3.DiskQESCovariantRadialSmallAmbientWeakSlice

/-! # Globally differentiable depth/time continuation of the actual disk

Clamping the *slope* rather than the height constructs genuine
global differentiable continuations by ordinary real primitives.
The physical depth derivative is positive and uniformly bounded
below by 3/4 on the closed physical chart, including its UV and
axis endpoints; the temporal derivative has norm at most 1/4.
Their clamped slopes retain these bounds globally, so actual
global primitives are strictly monotone in depth and have bounded
time-depth slope. The continuations agree exactly with the
physical radial solution on its closed chart. No artificial
endpoint differentiability of the height-clamped profiles is
assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.closedDepthRate {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):RadialClosedHeight :=
  ⟨fun t=>exp (S.pair.1.1 t)*(1+(t:ℝ)*S.spaceSlope t),
    (Real.continuous_exp.comp S.pair.1.1.continuous).mul
      (continuous_const.add (continuous_subtype_val.mul S.spaceSlope.continuous))⟩

theorem SmallActualCovariantRadialSolution.closed_depth_rate_lower {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : RadialClosedChart):
    (3/4:ℝ)≤S.closedDepthRate t := by
  have H:|S.pair.1.1 t|≤1/16:=(radial_small_box_bounds S.pair t).1
  have P:= (S.actual_slope_bounds t).1
  have T2:(t:ℝ)^2≤1:=by simpa using pow_le_pow_left₀ t.2.1 t.2.2 2
  have P0:|S.spaceSlope t|≤1/8:=by linarith only [P,T2]
  have R:|(t:ℝ)*S.spaceSlope t|≤1/8:=by
    rw [abs_mul,abs_of_nonneg t.2.1]
    nlinarith only [mul_le_mul t.2.2 P0 (abs_nonneg _) zero_le_one]
  have E: (15/16:ℝ)≤exp (S.pair.1.1 t):=by
    linarith only [Real.add_one_le_exp (S.pair.1.1 t),(abs_le.mp H).1]
  have E0:(7/8:ℝ)≤1+(t:ℝ)*S.spaceSlope t:=by linarith only [(abs_le.mp R).1]
  change (3/4:ℝ)≤exp (S.pair.1.1 t)*(1+(t:ℝ)*S.spaceSlope t)
  have L:=mul_le_mul E E0 (by norm_num : 0≤(7/8:ℝ)) (exp_pos (S.pair.1.1 t)).le
  linarith only [L]

theorem SmallActualCovariantRadialSolution.closed_time_rate_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : RadialClosedChart):
    |S.timeSlope t|≤1/4 := by
  have P:=(S.actual_slope_bounds t).2
  have T2:(t:ℝ)^2≤1:=by simpa using pow_le_pow_left₀ t.2.1 t.2.2 2
  linarith only [P,T2]

def SmallActualCovariantRadialSolution.globalDepth {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : ℝ):ℝ:=
  ∫s in (0:ℝ)..t,radialClosedHeightExtension S.closedDepthRate s

def SmallActualCovariantRadialSolution.globalTime {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : ℝ):ℝ:=
  ∫s in (0:ℝ)..t,radialClosedHeightExtension S.timeSlope s

theorem SmallActualCovariantRadialSolution.global_depth_derivative {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : ℝ):
    HasDerivAt S.globalDepth (radialClosedHeightExtension S.closedDepthRate t) t := by
  have C:=radial_closed_height_extension_continuous S.closedDepthRate
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 t)
    C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

theorem SmallActualCovariantRadialSolution.global_time_derivative {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : ℝ):
    HasDerivAt S.globalTime (radialClosedHeightExtension S.timeSlope t) t := by
  have C:=radial_closed_height_extension_continuous S.timeSlope
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 t)
    C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

theorem SmallActualCovariantRadialSolution.global_depth_derivative_lower {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : ℝ):
    (3/4:ℝ)≤deriv S.globalDepth t := by
  rw [(S.global_depth_derivative t).deriv]
  exact S.closed_depth_rate_lower _

theorem SmallActualCovariantRadialSolution.global_time_derivative_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : ℝ):
    |deriv S.globalTime t|≤1/4 := by
  rw [(S.global_time_derivative t).deriv]
  exact S.closed_time_rate_bound _

theorem SmallActualCovariantRadialSolution.global_depth_continuous {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):Continuous S.globalDepth :=
  continuous_iff_continuousAt.mpr fun t=>(S.global_depth_derivative t).continuousAt

theorem SmallActualCovariantRadialSolution.global_time_continuous {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):Continuous S.globalTime :=
  continuous_iff_continuousAt.mpr fun t=>(S.global_time_derivative t).continuousAt

theorem SmallActualCovariantRadialSolution.global_primitives_anchor {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):S.globalDepth 0=0 ∧ S.globalTime 0=0 := by
  unfold SmallActualCovariantRadialSolution.globalDepth SmallActualCovariantRadialSolution.globalTime
  simp

theorem SmallActualCovariantRadialSolution.global_time_physical_eq {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    S.globalTime t=S.time t := by
  unfold SmallActualCovariantRadialSolution.time
  rw [radial_closed_height_extension_eq _ T]
  rfl

theorem SmallActualCovariantRadialSolution.depth_rate_matches_actual {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    deriv S.dimensionlessDepth t=radialClosedHeightExtension S.closedDepthRate t := by
  rw [(S.depth_derivative T).deriv]
  have T0:=Ioo_subset_Icc_self T
  unfold SmallActualCovariantRadialSolution.height
  rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,
    radial_closed_height_extension_eq _ T0]
  rfl

theorem SmallActualCovariantRadialSolution.global_depth_physical_eq {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    S.globalDepth t=S.dimensionlessDepth t := by
  by_cases Z:t=0
  · subst t;rw [S.global_primitives_anchor.1,S.depth_endpoints.1]
  have T0:0<t:=lt_of_le_of_ne T.1 (Ne.symm Z)
  let f:=fun s=>S.globalDepth s-S.dimensionlessDepth s
  have D:DifferentiableOn ℝ f (Ioo (0:ℝ) t):=by
    intro s W
    exact ((S.global_depth_derivative s).sub (S.depth_derivative ⟨W.1,W.2.trans_le T.2⟩)).differentiableAt.differentiableWithinAt
  obtain ⟨c,C,E⟩:=exists_deriv_eq_slope f T0
    (S.global_depth_continuous.sub S.depth_continuous).continuousOn D
  have C0:c∈Ioo (0:ℝ) 1:=⟨C.1,C.2.trans_le T.2⟩
  have D0:deriv f c=0:=by
    unfold f
    have J:=((S.global_depth_derivative c).sub (S.depth_derivative C0)).deriv
    change deriv (fun s=>S.globalDepth s-S.dimensionlessDepth s) c=
      radialClosedHeightExtension S.closedDepthRate c-exp (S.height c)*(1+c*radialClosedHeightExtension S.spaceSlope c) at J
    rw [J,←(S.depth_derivative C0).deriv,S.depth_rate_matches_actual C0,sub_self]
  rw [D0] at E
  have E0:(f t-f 0)/(t-0)=0:=E.symm
  have E1:= (div_eq_zero_iff.mp E0).resolve_right (by linarith only [T0])
  unfold f at E1
  rw [S.global_primitives_anchor.1,S.depth_endpoints.1] at E1
  linarith only [E1]

theorem SmallActualCovariantRadialSolution.global_depth_increase {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {a b : ℝ} (AB : a<b):
    (3/4)*(b-a)≤S.globalDepth b-S.globalDepth a := by
  have D:DifferentiableOn ℝ S.globalDepth (Ioo a b):=fun t T=>
    (S.global_depth_derivative t).differentiableAt.differentiableWithinAt
  obtain ⟨c,C,E⟩:=exists_deriv_eq_slope S.globalDepth AB S.global_depth_continuous.continuousOn D
  have L:=S.global_depth_derivative_lower c
  rw [E] at L
  exact (le_div_iff₀ (sub_pos.mpr AB)).mp L

theorem SmallActualCovariantRadialSolution.global_depth_strict_mono {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):StrictMono S.globalDepth:=by
  intro a b AB
  linarith only [S.global_depth_increase AB,AB]

theorem SmallActualCovariantRadialSolution.global_time_difference {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {a b : ℝ} (AB : a<b):
    |S.globalTime b-S.globalTime a|≤(1/4)*(b-a) := by
  have D:DifferentiableOn ℝ S.globalTime (Ioo a b):=fun t T=>
    (S.global_time_derivative t).differentiableAt.differentiableWithinAt
  obtain ⟨c,C,E⟩:=exists_deriv_eq_slope S.globalTime AB S.global_time_continuous.continuousOn D
  have L:=S.global_time_derivative_bound c
  rw [E,abs_div,abs_of_pos (sub_pos.mpr AB)] at L
  exact (div_le_iff₀ (sub_pos.mpr AB)).mp L

theorem SmallActualCovariantRadialSolution.global_depth_surjective {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):Function.Surjective S.globalDepth := by
  intro z
  let r:=2*(|z|+1)
  have R:0<r:=by unfold r;positivity
  have E:=S.global_depth_increase (a:=0) (b:=r) R
  have F:=S.global_depth_increase (a:=-r) (b:=0) (neg_lt_zero.mpr R)
  rw [S.global_primitives_anchor.1] at E F
  have Z:z∈Icc (S.globalDepth (-r)) (S.globalDepth r):=by
    have E0: z≤|z|:=le_abs_self _
    have F0: -|z|≤z:=neg_abs_le _
    exact ⟨by unfold r at F;linarith only [F,F0,abs_nonneg z],
      by unfold r at E;linarith only [E,E0,abs_nonneg z]⟩
  obtain ⟨x,_,X⟩:=intermediate_value_Icc (by linarith only [R] : -r≤r) S.global_depth_continuous.continuousOn Z
  exact ⟨x,X⟩

#print axioms SmallActualCovariantRadialSolution.global_depth_physical_eq
#print axioms SmallActualCovariantRadialSolution.global_depth_surjective
end AdS4CFT3.DiskQES.Covariant
