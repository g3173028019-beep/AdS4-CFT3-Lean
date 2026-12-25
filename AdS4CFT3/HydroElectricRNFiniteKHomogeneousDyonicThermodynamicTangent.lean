import AdS4CFT3.HydroElectricRNFiniteKHomogeneousScalarCovariant
import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkStressBridge
/-!
# Homogeneous dyonic static thermodynamic normal modes as true parameter tangents

At fixed bulk Einstein-Maxwell coupling a>0, vary the
blackening mass coefficient and the two independent scaled
charge components q,p. The orthogonal charge-angle direction
does not change the metric to first order. The regular EF
scalar solution's B is an infinitesimal time-coordinate
rescaling; M and Q are precisely the mass and radial charge
variations, and P is the independent magnetic-angle tangent.
The following are genuine ordinary derivatives of the exact
polynomial black-brane parameter family, not formal jets.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous.Scalar
open AdS4CFT3.Planar.Dyon
open DyonicBulk

def chargeDeltaQ (c b Q P:ℂ):ℂ:= -c*Q-b*P
def chargeDeltaP (c b Q P:ℂ):ℂ:= -b*Q+c*P
def electricRay (a:ℝ) (c b Q P:ℂ) (t:ℝ):ℂ:=c*(a:ℂ)+(t:ℂ)*chargeDeltaQ c b Q P
def magneticRay (a:ℝ) (c b Q P:ℂ) (t:ℝ):ℂ:=b*(a:ℂ)+(t:ℂ)*chargeDeltaP c b Q P
def dyonicBlackeningRay (a:ℝ) (c b M Q P:ℂ) (t u:ℝ):ℂ:=
  1-(1+(a:ℂ)+(t:ℂ)*M)*(u:ℂ)^3+
    ((electricRay a c b Q P t)^2+(magneticRay a c b Q P t)^2)/(a:ℂ)*(u:ℂ)^4

def dyonicTimeScale (B:ℂ) (t:ℝ):ℂ:=1-(t:ℂ)*B
def dyonicMetricVVRay (a:ℝ) (c b B M Q P:ℂ) (t u:ℝ):ℂ:=
  -dyonicBlackeningRay a c b M Q P t u*(dyonicTimeScale B t)^2
def dyonicMetricVURay (B:ℂ) (t:ℝ):ℂ:= -dyonicTimeScale B t
def dyonicFieldVURay (a:ℝ) (c b B Q P:ℂ) (t:ℝ):ℂ:=electricRay a c b Q P t*dyonicTimeScale B t

lemma charge_delta_projection {c b:ℂ} (angle:c^2+b^2=1) (Q P:ℂ):
    c*chargeDeltaQ c b Q P+b*chargeDeltaP c b Q P= -Q:=by
  unfold chargeDeltaQ chargeDeltaP
  linear_combination (norm:=ring) -Q*angle
lemma charge_angle_projection {c b:ℂ} (angle:c^2+b^2=1) (Q P:ℂ):
    -b*chargeDeltaQ c b Q P+c*chargeDeltaP c b Q P=P:=by
  unfold chargeDeltaQ chargeDeltaP
  linear_combination (norm:=ring) P*angle
lemma dyonic_ray_background {a:ℝ} (a0:a≠0) {c b:ℂ} (angle:c^2+b^2=1) (M Q P:ℂ) (u:ℝ):
    dyonicBlackeningRay a c b M Q P 0 u=(f a u:ℂ):=by
  have H:(c*(a:ℂ))^2+(b*(a:ℂ))^2=(a:ℂ)^2:=by
    linear_combination (norm:=ring) (a:ℂ)^2*angle
  unfold dyonicBlackeningRay electricRay magneticRay f
  push_cast
  simp only [ofReal_zero,zero_mul,add_zero]
  rw [H]
  field_simp [ofReal_ne_zero.mpr a0]
lemma electricRay_D (a:ℝ) (c b Q P:ℂ):HasDerivAt (electricRay a c b Q P) (chargeDeltaQ c b Q P) 0:=by
  have h:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt
  change HasDerivAt (fun t:ℝ=>c*(a:ℂ)+(t:ℂ)*chargeDeltaQ c b Q P) _ _
  simpa only [one_mul] using (h.mul_const (chargeDeltaQ c b Q P)).const_add (c*(a:ℂ))
lemma magneticRay_D (a:ℝ) (c b Q P:ℂ):HasDerivAt (magneticRay a c b Q P) (chargeDeltaP c b Q P) 0:=by
  have h:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt
  change HasDerivAt (fun t:ℝ=>b*(a:ℂ)+(t:ℂ)*chargeDeltaP c b Q P) _ _
  simpa only [one_mul] using (h.mul_const (chargeDeltaP c b Q P)).const_add (b*(a:ℂ))
theorem dyonic_blackening_parameter_derivative {a:ℝ} (a0:a≠0) {c b:ℂ} (angle:c^2+b^2=1)
    (M Q P:ℂ) (u:ℝ):HasDerivAt (fun t=>dyonicBlackeningRay a c b M Q P t u)
      (-M*(u:ℂ)^3-2*Q*(u:ℂ)^4) 0:=by
  have h:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt
  have q:=electricRay_D a c b Q P
  have p:=magneticRay_D a c b Q P
  have m:=((h.mul_const M).const_add (1+(a:ℂ))).mul_const ((u:ℂ)^3)
  have T:=(((q.fun_pow 2).fun_add (p.fun_pow 2)).div_const (a:ℂ)).mul_const ((u:ℂ)^4)
  apply (((hasDerivAt_const 0 (1:ℂ)).fun_sub m).fun_add T).congr_deriv
  unfold electricRay magneticRay
  norm_num
  have E:((2:ℂ)*(c*(a:ℂ))*chargeDeltaQ c b Q P+2*(b*(a:ℂ))*chargeDeltaP c b Q P)/(a:ℂ)= -2*Q:=by
    apply (div_eq_iff (ofReal_ne_zero.mpr a0)).mpr
    linear_combination (norm:=ring) (2*(a:ℂ))*charge_delta_projection angle Q P
  change -(M*(u:ℂ)^3)+((2:ℂ)*(c*(a:ℂ))*chargeDeltaQ c b Q P+2*(b*(a:ℂ))*chargeDeltaP c b Q P)/(a:ℂ)*(u:ℂ)^4= _
  rw [E]
  ring

lemma time_scale_D (B:ℂ):HasDerivAt (dyonicTimeScale B) (-B) 0:=by
  have h:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt
  change HasDerivAt (fun t:ℝ=>1-(t:ℂ)*B) (-B) 0
  simpa only [one_mul,zero_sub] using (hasDerivAt_const 0 (1:ℂ)).fun_sub (h.mul_const B)

theorem dyonic_scalar_metric_parameter_derivatives {a:ℝ} (a0:a≠0) {c b:ℂ} (angle:c^2+b^2=1)
    (B M Q P:ℂ) (u:ℝ):
    HasDerivAt (fun t=>dyonicMetricVVRay a c b B M Q P t u) (metricValue a B M Q u) 0∧
    HasDerivAt (dyonicMetricVURay B) B 0:=by
  have T:=time_scale_D B
  have F:=dyonic_blackening_parameter_derivative a0 angle M Q P u
  constructor
  · apply (F.neg.fun_mul (T.fun_pow 2)).congr_deriv
    simp only [Pi.neg_apply]
    rw [dyonic_ray_background a0 angle]
    unfold metricValue dyonicTimeScale
    norm_num
    ring
  · have h:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt
    have D:HasDerivAt (fun t:ℝ=>(t:ℂ)*B-1) B 0:=by simpa only [one_mul] using (h.mul_const B).sub_const 1
    apply D.congr_of_eventuallyEq
    filter_upwards [] with t
    unfold dyonicMetricVURay dyonicTimeScale
    ring

theorem actual_dyonic_scalar_charge_parameter_derivatives (a:ℝ) (c b B Q P:ℂ):
    HasDerivAt (dyonicFieldVURay a c b B Q P) (chargeDeltaQ c b Q P-c*(a:ℂ)*B) 0∧
    HasDerivAt (magneticRay a c b Q P) (chargeDeltaP c b Q P) 0:=by
  refine ⟨?_,magneticRay_D a c b Q P⟩
  apply ((electricRay_D a c b Q P).fun_mul (time_scale_D B)).congr_deriv
  unfold electricRay dyonicTimeScale
  norm_num
  ring

/-- Independent orthogonal charge direction remains visible in the
true magnetic/electric variations while leaving the metric unchanged. -/
theorem pure_charge_angle_tangent {a:ℝ} (a0:a≠0) {c b:ℂ} (angle:c^2+b^2=1) (P:ℂ) (u:ℝ):
    HasDerivAt (fun t=>dyonicBlackeningRay a c b 0 0 P t u) 0 0∧
    HasDerivAt (electricRay a c b 0 P) (-b*P) 0∧
    HasDerivAt (magneticRay a c b 0 P) (c*P) 0:=by
  refine ⟨?_,?_,?_⟩
  · simpa using dyonic_blackening_parameter_derivative a0 angle 0 0 P u
  · simpa [chargeDeltaQ] using electricRay_D a c b 0 P
  · simpa [chargeDeltaP] using magneticRay_D a c b 0 P

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous.Scalar
