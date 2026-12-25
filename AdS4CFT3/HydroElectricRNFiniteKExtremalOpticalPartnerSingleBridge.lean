import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdUniform
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalActualWave
/-!
# Agreement of the uniform threshold action with the actual nonzero-s
single-integral partner wave

The clipped kernel is the integrated exponential ratio of
the true extremal optical phases. At nonzero frequency it
equals precisely the previously derived single Volterra
action for the vanishing partner load. This gives the
genuine radial differential equation rather than independent
frequency and radial solution prescriptions.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma optical_partner_patch {s:ℂ} (S:s∈closedRight):
    Patch 0 1 1 8 (w 3 s) opticalPartnerLoad id:=by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,optical_partner_continuous.continuousOn,
    continuous_id.continuousOn,?_,ext_weight_order S,?_,?_⟩
  · intro x X;exact (ext_weightD X s).continuousAt.continuousWithinAt
  · intro x X;exact w_nonzero 3 s x
  · intro x X;exact (optical_partner_weight_bound ⟨X.1.le,X.2⟩).trans (by linarith [X.2])
  · intro x X;simp

lemma partner_weight_ratio (s:ℂ) {x y:ℝ} (xy:y≤x):
    Complex.exp (-2*s*(opticalGap x y:ℂ))=w 3 s y/w 3 s x:=by
  unfold opticalGap w phase
  rw [max_eq_left xy,←Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma threshold_single_driving {s:ℂ} (s0:s≠0) {x:ℝ} (X:x∈Icc 0 1)
    (h:ℝ→ℂ) {y:ℝ} (Y:y∈Icc 0 x):
    thresholdDriving s h x y=(driving 0 1 (fun _=>1) opticalPartnerLoad h y-
      driving 0 1 (w 3 s) opticalPartnerLoad h y/w 3 s x)/(2*s):=by
  rcases Y.1.eq_or_lt with E|E
  · subst y
    simp [thresholdDriving,opticalThresholdKernel,driving,trim]
  have U:y∈Ioc (0:ℝ) 1:=⟨E,Y.2.trans X.2⟩
  simp only [thresholdDriving,opticalThresholdKernel,driving,trim,if_pos U,one_mul]
  rw [threshold_kernel_nonzero_frequency s0,partner_weight_ratio s Y.2]
  ring

theorem threshold_action_eq_single {s:ℂ} (S:s∈closedRight) (s0:s≠0)
    {h:ℝ→ℂ} (C:Continuous h) {x:ℝ} (X:x∈Icc 0 1):
    thresholdAction s h x=singleAction s (w 3 s) opticalPartnerLoad h x:=by
  rw [threshold_action_truncate S C X]
  obtain ⟨B,B0,H⟩:=slab_bdd (R:=0) (b:=1) C.continuousOn
  let P:=optical_partner_patch S
  have I:IntervalIntegrable (driving 0 1 (fun _=>1) opticalPartnerLoad h) volume 0 x:=
    (onePatch P).driving_int C.continuousOn B0 H 0 x
  have J:IntervalIntegrable (driving 0 1 (w 3 s) opticalPartnerLoad h) volume 0 x:=
    P.driving_int C.continuousOn B0 H 0 x
  calc
    _=(∫ y in (0:ℝ)..x,(driving 0 1 (fun _=>1) opticalPartnerLoad h y-
        driving 0 1 (w 3 s) opticalPartnerLoad h y/w 3 s x)/(2*s)):=by
      apply intervalIntegral.integral_congr
      intro y Y
      rw [uIcc_of_le X.1] at Y
      exact threshold_single_driving s0 X h Y
    _=singleAction s (w 3 s) opticalPartnerLoad h x:=by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_sub I (J.div_const _),intervalIntegral.integral_div]
      rfl

theorem threshold_selected_single {s:ℂ} (S:s∈closedRight) (s0:s≠0) (H:ℂ):
    SingleSolves s (w 3 s) opticalPartnerLoad H (thresholdSelected H s):=by
  have A:=threshold_selected_spec H S
  refine ⟨A.continuous,?_⟩
  intro x X
  rw [←threshold_action_eq_single S s0 A.continuous X]
  exact A.equation x X

def thresholdMomentum (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  Jost.inner 0 1 (w 3 s) opticalPartnerLoad Y x/w 3 s x
def thresholdSlope (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=thresholdMomentum s Y x/(p 3 x:ℂ)

lemma threshold_momentum_deriv {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (thresholdMomentum s Y) (opticalPartnerLoad x*Y x-2*s*thresholdSlope s Y x) x:=by
  let P:=optical_partner_patch S
  have X':x∈Ioc (0:ℝ) 1:=⟨X.1,X.2.le⟩
  have w0:=w_nonzero 3 s x
  have p0:=ext_p_nonzero X'
  apply ((P.inner_jet A.continuous X).fun_div (ext_weightD X' s) w0).congr_deriv
  unfold thresholdSlope thresholdMomentum
  push_cast
  field_simp [w0,p0] <;>ring

theorem threshold_field_deriv {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight) (s0:s≠0)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt Y (thresholdSlope s Y x) x:=by
  let P:=optical_partner_patch S
  have J:HasDerivAt (inner 0 1 (fun _=>1) opticalPartnerLoad Y) (opticalPartnerLoad x*Y x) x:=by
    simpa only [one_mul] using (onePatch P).inner_jet A.continuous X
  have D:=((J.fun_sub (threshold_momentum_deriv S A X)).div_const (2*s)).const_add H
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · field_simp [s0] <;>ring
  · filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
    exact A.equation v ⟨V.1.le,V.2.le⟩

def thresholdAcceleration (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (opticalPartnerLoad x*Y x+((fp 3 (1-x):ℂ)-2*s)*thresholdSlope s Y x)/(p 3 x:ℂ)

theorem threshold_slope_deriv {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (thresholdSlope s Y) (thresholdAcceleration s Y x) x:=by
  have p0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  apply ((threshold_momentum_deriv S A X).fun_div ((pD 3 x).ofReal_comp) p0).congr_deriv
  unfold thresholdAcceleration thresholdSlope
  push_cast
  field_simp [p0]
  ring

theorem threshold_actual_partner_equation (s:ℂ) (Y:ℝ→ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    (p 3 x:ℂ)*thresholdAcceleration s Y x+(-(fp 3 (1-x):ℂ)+2*s)*thresholdSlope s Y x-opticalPartnerLoad x*Y x=0:=by
  unfold thresholdAcceleration
  field_simp [ext_p_nonzero ⟨X.1,X.2.le⟩] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
