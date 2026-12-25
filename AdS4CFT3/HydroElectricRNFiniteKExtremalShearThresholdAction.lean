import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalPartnerSingleBridge
/-!
# Actual uniform zero-frequency Volterra action for homogeneous extremal shear

The k=0 shear master has compact load −12x(1−x). It vanishes
at the double horizon, so the already checked uniform
threshold kernel can be reused exactly by multiplying its
partner load by a bounded continuous factor. This is the
true shear action, including zero frequency, not a
perturbative small-frequency surrogate.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

def shearFactor (x:ℝ):ℂ:=
  let z:ℝ:=projIcc 0 1 threshWidth x
  (-6*(1-z)/(4-3*z):ℝ)

lemma shear_factor_value {x:ℝ} (X:x∈Icc 0 1):
    shearFactor x=(-6*(1-x)/(4-3*x):ℝ):=by unfold shearFactor;rw [projIcc_of_mem threshWidth X]
lemma shear_factor_continuous:Continuous shearFactor:=by
  let f:ℝ→ℝ:=fun x=> -6*(1-x)/(4-3*x)
  have C:ContinuousOn f (Icc 0 1):=by
    change ContinuousOn (fun x:ℝ=>-6*(1-x)/(4-3*x)) (Icc 0 1)
    exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) (fun x X=> (show 0<4-3*x by linarith [X.2]).ne')
  exact Complex.continuous_ofReal.comp (C.restrict.comp continuous_projIcc)
lemma shear_factor_bound {x:ℝ} (X:x∈Icc 0 1):‖shearFactor x‖≤2:=by
  rw [shear_factor_value X,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num:0≤(6:ℝ)),
    abs_of_nonneg (sub_nonneg.mpr X.2),abs_of_pos (show 0<4-3*x by linarith [X.2])]
  apply (div_le_iff₀ (show 0<4-3*x by linarith [X.2])).mpr
  linarith

lemma shear_load_factor {x:ℝ} (X:x∈Icc 0 1):
    opticalPartnerLoad x*shearFactor x=load 3 0 (c0 3) x:=by
  rw [shear_factor_value X,homogeneous_shear_load]
  unfold opticalPartnerLoad
  push_cast
  have n:(4-3*(x:ℂ))≠0:=by
    exact_mod_cast (show (4-3*x:ℝ)≠0 from (show 0<4-3*x by linarith [X.2]).ne')
  have N:4-(x:ℂ)*3≠0:=by simpa [mul_comm] using n
  field_simp [n,N] <;>ring

def shearThresholdAction (s:ℂ) (h:ℝ→ℂ) (x:ℝ):ℂ:=
  thresholdAction s (shearFactor*h) x

lemma shear_threshold_radial_continuous {s:ℂ} (S:s∈closedRight) {h:ℝ→ℂ} (C:Continuous h):
    ContinuousOn (shearThresholdAction s h) (Icc 0 1):=
  threshold_action_radial_continuous S (shear_factor_continuous.mul C)

lemma shear_threshold_action_sub {s:ℂ} (S:s∈closedRight) {h j:ℝ→ℂ} (C:Continuous h) (D:Continuous j)
    {x:ℝ} (X:x∈Icc 0 1):
    shearThresholdAction s (h-j) x=shearThresholdAction s h x-shearThresholdAction s j x:=by
  unfold shearThresholdAction
  have E:shearFactor*(h-j)=shearFactor*h-shearFactor*j:=by
    funext y;simp only [Pi.sub_apply,Pi.mul_apply,mul_sub]
  rw [E,threshold_action_linear_sub S (shear_factor_continuous.mul C) (shear_factor_continuous.mul D) X]

lemma shear_threshold_action_local {s:ℂ} {h j:ℝ→ℂ} (E:EqOn h j (Icc 0 1)) (x:ℝ):
    shearThresholdAction s h x=shearThresholdAction s j x:=by
  exact threshold_action_local (fun y Y=>by simp only [Pi.mul_apply];rw [E Y]) x

@[simp] lemma shear_threshold_action_zero (s:ℂ) (h:ℝ→ℂ):shearThresholdAction s h 0=0:=by
  simp [shearThresholdAction]

lemma shear_threshold_weighted_bound {s:ℂ} (S:s∈closedRight) {h:ℝ→ℂ} (C:Continuous h)
    {B rate x:ℝ} (B0:0≤B) (r0:0<rate) (X:x∈Icc 0 1)
    (H:∀y∈Ioc 0 1,‖h y‖≤B*weight rate 0 y):
    ‖shearThresholdAction s h x/(weight rate 0 x:ℂ)‖≤(16/rate)*B:=by
  have V:=threshold_action_weighted_bound S (shear_factor_continuous.mul C)
    (by positivity:0≤2*B) r0 X (fun y Y=>by
      rw [Pi.mul_apply,norm_mul]
      exact (mul_le_mul (shear_factor_bound ⟨Y.1.le,Y.2⟩) (H y Y) (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  exact V.trans_eq (by ring)

lemma shear_threshold_hol {x B:ℝ} (X:x∈Icc 0 1) {Y:ℂ→ℝ→ℂ}
    (C:∀s∈openRight,Continuous (Y s))
    (D:∀y∈Ioc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>Y s y) openRight)
    (H:∀s∈openRight,∀y∈Ioc (0:ℝ) 1,‖Y s y‖≤B):
    DifferentiableOn ℂ (fun s=>shearThresholdAction s (Y s) x) openRight:=by
  apply threshold_action_hol (B:=2*B) X
  · intro s S;exact shear_factor_continuous.mul (C s S)
  · intro y Y;exact (D y Y).const_mul (shearFactor y)
  · intro s S y Y
    rw [Pi.mul_apply,norm_mul]
    exact (mul_le_mul (shear_factor_bound ⟨Y.1.le,Y.2⟩) (H s S y Y) (norm_nonneg _) (by norm_num))

lemma shear_threshold_closed {x B:ℝ} (X:x∈Icc 0 1) {Y:ℂ→ℝ→ℂ}
    (C:∀s∈closedRight,Continuous (Y s))
    (D:∀y∈Ioc (0:ℝ) 1,ContinuousOn (fun s=>Y s y) closedRight)
    (H:∀s∈closedRight,∀y∈Ioc (0:ℝ) 1,‖Y s y‖≤B):
    ContinuousOn (fun s=>shearThresholdAction s (Y s) x) closedRight:=by
  apply threshold_action_closed (B:=2*B) X
  · intro s S;exact shear_factor_continuous.mul (C s S)
  · intro y Y;exact continuousOn_const.mul (D y Y)
  · intro s S y Y
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (shear_factor_bound ⟨Y.1.le,Y.2⟩) (H s S y Y) (norm_nonneg _) (by norm_num)

lemma shear_driving_factor (w h:ℝ→ℂ):
    driving 0 1 w opticalPartnerLoad (shearFactor*h)=driving 0 1 w (load 3 0 (c0 3)) h:=by
  funext y
  unfold driving trim
  split_ifs with Y
  · simp only [Pi.mul_apply]
    rw [←shear_load_factor ⟨Y.1.le,Y.2⟩]
    ring
  · rfl

theorem shear_threshold_actual_single {s:ℂ} (S:s∈closedRight) (s0:s≠0)
    {h:ℝ→ℂ} (C:Continuous h) {x:ℝ} (X:x∈Icc 0 1):
    shearThresholdAction s h x=singleAction s (w 3 s) (load 3 0 (c0 3)) h x:=by
  unfold shearThresholdAction
  rw [threshold_action_eq_single S s0 (shear_factor_continuous.mul C) X]
  unfold singleAction Jost.inner
  rw [shear_driving_factor (fun _=>1) h,shear_driving_factor (w 3 s) h]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
