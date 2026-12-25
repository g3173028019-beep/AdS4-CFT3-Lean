import AdS4CFT3.HydroElectricRNFluidGravityTensor
/-!
# Regular isobaric vector profile of the charged AdS₄ brane

Fix the local pressure m=(1+q²)h³ and unit spatial density gradient,
turn off the external field and work in the Landau frame. At first gradient
the Maxwell and stationary Einstein vector equations share a first
integral. Z=1−κu is their homogeneous electric zero mode, κ=4q²/[3(1+q²)].
Its Wronskian gives the full source-free radial gauge correction.
-/
noncomputable section
set_option maxHeartbeats 265000
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector

def k (a:ℝ) := 4*a/(3*(1+a))
def Z (a u:ℝ):ℝ:=1-k a*u
def absorption (a:ℝ):ℝ:=1-k a/2
def source (a u:ℝ):ℝ:=1-k a*(1+u)/2
def kernel (a u:ℝ):ℝ:=source a u/(Tensor.regularizer a u*(Z a u)^2)
def clamped (a t:ℝ):ℝ:=kernel a (Tensor.clip t)
def primitive (a u:ℝ):ℝ:=∫t in (0:ℝ)..u,clamped a t
def A (a u:ℝ):ℝ:= -Z a u*primitive a u
def responseSlope (a u:ℝ):ℝ:=k a*primitive a u-Z a u*kernel a u

theorem k_range {a:ℝ} (an:0≤a) (hot:a<3):0≤k a ∧ k a<1 := by
  have d:0<3*(1+a):=by positivity
  exact ⟨div_nonneg (by positivity) d.le,(div_lt_one d).mpr (by linarith)⟩

theorem zero_mode_positive {a u:ℝ} (an:0≤a) (hot:a<3) (h:u∈Icc (0:ℝ) 1):
    0<Z a u := by
  have K:=k_range an hot;unfold Z;apply sub_pos.mpr
  exact (mul_le_mul_of_nonneg_left h.2 K.1).trans_lt (by simpa using K.2)

theorem clamped_continuous {a:ℝ} (an:0≤a) (hot:a<3):Continuous (clamped a) := by
  have C:Continuous Tensor.clip:=continuous_const.max (continuous_id.min continuous_const)
  have D:Continuous (fun u=>Tensor.regularizer a (Tensor.clip u)):=by unfold Tensor.regularizer;fun_prop
  have z:Continuous (fun u=>Z a (Tensor.clip u)):=by unfold Z;fun_prop
  have N:Continuous (fun u=>source a (Tensor.clip u)):=by unfold source;fun_prop
  exact N.div (D.mul (z.pow 2)) (fun t=>mul_ne_zero (Tensor.regularizer_positive hot (Tensor.clipped t)).ne'
    (pow_ne_zero 2 (zero_mode_positive an hot (Tensor.clipped t)).ne'))

theorem primitive_derivative {a u:ℝ} (an:0≤a) (hot:a<3) (h:u∈Icc (0:ℝ) 1) :
    HasDerivAt (primitive a) (kernel a u) u := by
  have c:=clamped_continuous an hot
  have D:HasDerivAt (primitive a) (clamped a u) u:=intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable ..) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  simpa only [clamped,Tensor.clip_inside h] using D

theorem Z_derivative (a u:ℝ):HasDerivAt (Z a) (-k a) u := by
  apply (((hasDerivAt_id' u).const_mul (k a)).const_sub 1).congr_deriv;ring

theorem gauge_derivative {a u:ℝ} (an:0≤a) (hot:a<3) (h:u∈Icc (0:ℝ) 1) :
    HasDerivAt (A a) (responseSlope a u) u := by
  apply ((Z_derivative a u).neg.fun_mul (primitive_derivative an hot h)).congr_deriv;unfold responseSlope;simp only [Pi.neg_apply];ring

@[simp] theorem vanishing_source (a:ℝ):A a 0=0:=by simp [A,primitive]
theorem boundary_slope {a:ℝ} (an:0≤a) (hot:a<3):deriv (A a) 0= -absorption a:=by
  rw [(gauge_derivative an hot (show (0:ℝ)∈Icc (0:ℝ) 1 by simp)).deriv]
  simp [responseSlope,primitive,Z,kernel,source,Tensor.regularizer,absorption]

theorem wronskian {a u:ℝ} (an:0≤a) (hot:a<3) (h:u∈Icc (0:ℝ) 1):
    Tensor.black a u*(Z a u*deriv (A a) u+k a*A a u)= -(1-u)*source a u := by
  rw [Tensor.factor,(gauge_derivative an hot h).deriv]
  unfold responseSlope A kernel
  field_simp [(Tensor.regularizer_positive hot h).ne',(zero_mode_positive an hot h).ne'];ring

theorem finite_flux_weight {a:ℝ} (an:0≤a) :
    absorption a=(3+a)/(3*(1+a)) := by unfold absorption k;field_simp [show 1+a≠0 by positivity];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector
