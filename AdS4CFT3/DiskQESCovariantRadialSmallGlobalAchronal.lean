import AdS4CFT3.DiskQESCovariantRadialSmallPhysicalPair

/-! # Global acausality of the actual small coupled radial surface

Pointwise positivity of an induced Lorentzian Gram determinant
does not imply global achronality. For the constructed small
physical solution the *actual Poincaré depth* z(t)=t exp(h(t))
is uniformly strictly increasing, while actual time changes
slowly. An ordinary mean-value estimate on the full closed chart
gives |Δτ|≤|Δz|/3. After the common AdS dilation, every pair of
actual surface events has a strictly spacelike conformal gap
whenever their spatial points differ, including arbitrary angle
separation. This is a genuine global HRT geometric admissibility
property, independent of the local variational saddle proof.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.dimensionlessDepth {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : ℝ):ℝ:=depth t (S.height t)

theorem SmallActualCovariantRadialSolution.depth_continuous {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):Continuous S.dimensionlessDepth := by
  unfold SmallActualCovariantRadialSolution.dimensionlessDepth depth SmallActualCovariantRadialSolution.height
  exact (Real.continuous_exp.comp (radial_closed_height_extension_continuous S.pair.1.1)).mul continuous_id

theorem SmallActualCovariantRadialSolution.time_continuous {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):Continuous S.time :=
  radial_closed_height_extension_continuous _

theorem SmallActualCovariantRadialSolution.depth_derivative {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt S.dimensionlessDepth (exp (S.height t)*(1+t*radialClosedHeightExtension S.spaceSlope t)) t :=
  param_depth_d (hasDerivAt_id' t) (S.height_derivatives T).1

theorem SmallActualCovariantRadialSolution.depth_derivative_lower {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (3/4:ℝ)≤deriv S.dimensionlessDepth t := by
  have T0:=Ioo_subset_Icc_self T
  have H:|S.height t|≤1/16:=by
    unfold SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ T0]
    exact (radial_small_box_bounds S.pair ⟨t,T0⟩).1
  have P:|radialClosedHeightExtension S.spaceSlope t|≤t^2/8:=by
    rw [radial_closed_height_extension_eq _ T0]
    exact (S.actual_slope_bounds ⟨t,T0⟩).1
  have T2:t^2≤1:=by simpa using pow_le_pow_left₀ T.1.le T.2.le 2
  have P0:|radialClosedHeightExtension S.spaceSlope t|≤1/8:=by linarith only [P,T2]
  have R:|t*radialClosedHeightExtension S.spaceSlope t|≤1/8:=by
    rw [abs_mul,abs_of_pos T.1]
    nlinarith only [mul_le_mul T.2.le P0 (abs_nonneg _) zero_le_one]
  have E: (15/16:ℝ)≤exp (S.height t):=by
    linarith only [Real.add_one_le_exp (S.height t),(abs_le.mp H).1]
  have E0:(7/8:ℝ)≤1+t*radialClosedHeightExtension S.spaceSlope t:=by
    linarith only [(abs_le.mp R).1]
  rw [(S.depth_derivative T).deriv]
  have L:=mul_le_mul E E0 (by norm_num : 0≤(7/8:ℝ)) (exp_pos (S.height t)).le
  linarith only [L]

theorem SmallActualCovariantRadialSolution.time_derivative_upper {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    |deriv S.time t|≤1/4 := by
  rw [(S.height_derivatives T).2.deriv,radial_closed_height_extension_eq _ (Ioo_subset_Icc_self T)]
  have Q:= (S.actual_slope_bounds ⟨t,Ioo_subset_Icc_self T⟩).2
  have T2:t^2≤1:=by simpa using pow_le_pow_left₀ T.1.le T.2.le 2
  linarith only [Q,T2]

theorem SmallActualCovariantRadialSolution.depth_increase {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {a b : ℝ}
    (A : a∈Icc (0:ℝ) 1) (B : b∈Icc (0:ℝ) 1) (AB : a<b):
    (3/4)*(b-a)≤S.dimensionlessDepth b-S.dimensionlessDepth a := by
  have D:DifferentiableOn ℝ S.dimensionlessDepth (Ioo a b):=fun t T=>
    (S.depth_derivative ⟨A.1.trans_lt T.1,T.2.trans_le B.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c,C,E⟩:=exists_deriv_eq_slope S.dimensionlessDepth AB S.depth_continuous.continuousOn D
  have L:=S.depth_derivative_lower ⟨A.1.trans_lt C.1,C.2.trans_le B.2⟩
  rw [E] at L
  exact (le_div_iff₀ (sub_pos.mpr AB)).mp L

theorem SmallActualCovariantRadialSolution.time_difference {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {a b : ℝ}
    (A : a∈Icc (0:ℝ) 1) (B : b∈Icc (0:ℝ) 1) (AB : a<b):
    |S.time b-S.time a|≤(1/4)*(b-a) := by
  have D:DifferentiableOn ℝ S.time (Ioo a b):=fun t T=>
    (S.height_derivatives ⟨A.1.trans_lt T.1,T.2.trans_le B.2⟩).2.differentiableAt.differentiableWithinAt
  obtain ⟨c,C,E⟩:=exists_deriv_eq_slope S.time AB S.time_continuous.continuousOn D
  have L:=S.time_derivative_upper ⟨A.1.trans_lt C.1,C.2.trans_le B.2⟩
  rw [E,abs_div,abs_of_pos (sub_pos.mpr AB)] at L
  exact (div_le_iff₀ (sub_pos.mpr AB)).mp L

theorem SmallActualCovariantRadialSolution.depth_strict_monotone {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):StrictMonoOn S.dimensionlessDepth (Icc (0:ℝ) 1) := by
  intro a A b B AB
  have E:=S.depth_increase A B AB
  linarith only [E,AB]

theorem SmallActualCovariantRadialSolution.time_depth_contractivity {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {a b : ℝ} (A : a∈Icc (0:ℝ) 1) (B : b∈Icc (0:ℝ) 1):
    |S.time b-S.time a|≤(1/3)*|S.dimensionlessDepth b-S.dimensionlessDepth a| := by
  rcases lt_trichotomy a b with L|E|R
  · have Z:=S.depth_increase A B L
    have V:=S.time_difference A B L
    rw [abs_of_pos (sub_pos.mpr (S.depth_strict_monotone A B L))]
    linarith only [Z,V]
  · subst b;simp
  · have Z:=S.depth_increase B A R
    have V:=S.time_difference B A R
    rw [abs_sub_comm (S.time b),abs_sub_comm (S.dimensionlessDepth b),
      abs_of_pos (sub_pos.mpr (S.depth_strict_monotone B A R))]
    linarith only [Z,V]

def SmallActualCovariantRadialSolution.actualEvent {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u t φ : ℝ):Event:=
  centerEvent t u (S.height t) (S.time t) φ

theorem SmallActualCovariantRadialSolution.actual_event_time_depth_contractivity {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {a b : ℝ}
    (A : a∈Icc (0:ℝ) 1) (B : b∈Icc (0:ℝ) 1) (φ η : ℝ):
    |(S.actualEvent u b η).time-(S.actualEvent u a φ).time|≤
      (1/3)*|(S.actualEvent u b η).spatial.z-(S.actualEvent u a φ).spatial.z| := by
  have E:∀t θ:ℝ,(S.actualEvent u t θ).spatial.z=exp u*S.dimensionlessDepth t:=by
    intro t θ
    unfold SmallActualCovariantRadialSolution.actualEvent centerEvent polarPoint cylindricalPoint
      SmallActualCovariantRadialSolution.dimensionlessDepth depth
    rw [exp_add]
    ring
  rw [E,E]
  change |exp u*S.time b-exp u*S.time a|≤(1/3)*|exp u*S.dimensionlessDepth b-exp u*S.dimensionlessDepth a|
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul,abs_of_pos (exp_pos u)]
  nlinarith only [mul_le_mul_of_nonneg_left (S.time_depth_contractivity A B) (exp_nonneg u)]

def conformalEventGap (X Y : Event):ℝ:=
  (X.spatial.x-Y.spatial.x)^2+(X.spatial.y-Y.spatial.y)^2+(X.spatial.z-Y.spatial.z)^2-(X.time-Y.time)^2

theorem SmallActualCovariantRadialSolution.actual_global_pair_gap {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {a b : ℝ}
    (A : a∈Icc (0:ℝ) 1) (B : b∈Icc (0:ℝ) 1) (φ η : ℝ):
    let X:=S.actualEvent u b η
    let Y:=S.actualEvent u a φ
    (X.spatial.x-Y.spatial.x)^2+(X.spatial.y-Y.spatial.y)^2+(8/9)*(X.spatial.z-Y.spatial.z)^2≤
      conformalEventGap X Y := by
  dsimp only
  have E:=S.actual_event_time_depth_contractivity u A B φ η
  have E0:=pow_le_pow_left₀ (abs_nonneg _) E 2
  rw [sq_abs,mul_pow,sq_abs] at E0
  unfold conformalEventGap
  nlinarith only [E0]

theorem SmallActualCovariantRadialSolution.actual_global_strict_spacelike_pair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {a b : ℝ}
    (A : a∈Icc (0:ℝ) 1) (B : b∈Icc (0:ℝ) 1) (φ η : ℝ)
    (N : (S.actualEvent u b η).spatial≠(S.actualEvent u a φ).spatial):
    0<conformalEventGap (S.actualEvent u b η) (S.actualEvent u a φ) := by
  let X:=S.actualEvent u b η
  let Y:=S.actualEvent u a φ
  have E:=S.actual_global_pair_gap u A B φ η
  change (X.spatial.x-Y.spatial.x)^2+(X.spatial.y-Y.spatial.y)^2+(8/9)*(X.spatial.z-Y.spatial.z)^2≤conformalEventGap X Y at E
  apply lt_of_lt_of_le ?_ E
  by_contra! F
  have Nx:=sq_nonneg (X.spatial.x-Y.spatial.x)
  have Ny:=sq_nonneg (X.spatial.y-Y.spatial.y)
  have Nz:=sq_nonneg (X.spatial.z-Y.spatial.z)
  have X0:X.spatial.x-Y.spatial.x=0:=sq_eq_zero_iff.mp (by nlinarith only [F,Nx,Ny,Nz])
  have Y0:X.spatial.y-Y.spatial.y=0:=sq_eq_zero_iff.mp (by nlinarith only [F,Nx,Ny,Nz])
  have Z0:X.spatial.z-Y.spatial.z=0:=sq_eq_zero_iff.mp (by nlinarith only [F,Nx,Ny,Nz])
  apply N
  change UpperCoord.mk X.spatial.x X.spatial.y X.spatial.z=UpperCoord.mk Y.spatial.x Y.spatial.y Y.spatial.z
  rw [sub_eq_zero.mp X0,sub_eq_zero.mp Y0,sub_eq_zero.mp Z0]

#print axioms SmallActualCovariantRadialSolution.actual_global_strict_spacelike_pair
end AdS4CFT3.DiskQES.Covariant
