import AdS4CFT3.HydroElectricRNDyonicTensorHorizonConstraint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# A real optical clock on the full exterior of the hot dyonic brane

The arbitrary origin of the tortoise coordinate is h+1. The integral
never crosses the horizon, even when r<h+1. Its derivative is the inverse
of the actual laboratory lapse, and the latter has hot normal slope 4πT.
These are precisely the geometric inputs to the global Jost construction;
no near-horizon Taylor coefficient of the solution is assumed.
-/
noncomputable section
open Set Filter Real Complex MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open Flow

def optical (h n b r:ℝ):ℝ:=∫u in (h+1)..r,(black h n b u)⁻¹

theorem hot_normal {h n b:ℝ} (hp:0<h):
    Tendsto (fun r:ℝ=>black h n b r/(r-h)) (𝓝[>]h) (𝓝 (4*Real.pi*temperature h n b)):=by
  have p:ContinuousAt (fun r:ℝ=>q h n b r/r^2) h:=
    (qD h n b h).continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero _ hp.ne')
  have val:q h n b h/h^2=4*Real.pi*temperature h n b:=by rw [horizon_q hp.ne'];field_simp [hp.ne']
  have g:=p.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi h))
  change Tendsto (fun r:ℝ=>q h n b r/r^2) (𝓝[>]h) (𝓝 (q h n b h/h^2)) at g
  rw [val] at g;apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have E:=(factorization (h:=h) (r:=r) hp.ne' (hp.trans hr).ne' n b).1
  apply (div_eq_div_iff (pow_ne_zero 2 (hp.trans hr).ne') (sub_ne_zero.mpr (ne_of_gt hr))).mpr
  linear_combination (norm:=ring) -E

theorem opticalD {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r):
    HasDerivAt (optical h n b) (black h n b r)⁻¹ r:=by
  let f:=fun u:ℝ=>(black h n b u)⁻¹
  have d (u:ℝ) (hu:h<u):ContinuousAt f u:=
    ((metric_jets (hp.trans hu) h n b).1.continuousAt).inv₀ (lapse_positive hp hot hu).ne'
  have region:uIcc (h+1) r⊆Ioi h:=by
    intro x X;exact (lt_min (lt_add_one h) hr).trans_le X.1
  have c:ContinuousOn f (uIcc (h+1) r):=fun x X=>(d x (region X)).continuousWithinAt
  have meas:Measurable f:=by unfold f black;fun_prop
  exact intervalIntegral.integral_hasDerivAt_right c.intervalIntegrable
    meas.stronglyMeasurable.stronglyMeasurableAtFilter (d r hr)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
