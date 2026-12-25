import AdS4CFT3.HydroElectricRNVectorIsobaricProfile
/-! # Both coupled vector radial equations and the conserved Maxwell current
The forced gauge equation is obtained by differentiating the true
Wronskian, not assumed. Restoring the metric shift by a radial integral
simultaneously satisfies the Einstein first integral and makes the
Maxwell current independent of radius.
-/
noncomputable section
set_option maxHeartbeats 340000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector

def fSlope (a u:ℝ) := -3*(1+a)*u^2+4*a*u^3
def radialGauge (a u:ℝ) :=Tensor.black a u*deriv (A a) u
def drag (a u:ℝ) :=∫t in (0:ℝ)..u,t^2*A a t
def gauss (a u:ℝ) := -(radialGauge a u)+4*a*drag a u+u

theorem black_derivative (a u:ℝ):HasDerivAt (Tensor.black a) (fSlope a u) u := by
  have X:=hasDerivAt_id' u
  apply ((((X.fun_pow 3).const_mul (1+a)).const_sub 1).fun_add ((X.fun_pow 4).const_mul a)).congr_deriv
  unfold fSlope;ring

theorem zero_mode_equation {a:ℝ} (an:0≤a) (u:ℝ) :
    k a*fSlope a u= -4*a*u^2*Z a u := by
  unfold k fSlope Z k;field_simp [show 1+a≠0 by positivity];ring

theorem forced_source_primitive (a u:ℝ):
    HasDerivAt (fun t:ℝ=> -(1-t)*source a t) (Z a u) u := by
  have X:=hasDerivAt_id' u
  have S:HasDerivAt (source a) (-k a/2) u:=by
    apply ((((X.const_add 1).const_mul (k a)).div_const 2).const_sub 1).congr_deriv;ring
  apply (((X.const_sub 1).neg).fun_mul S).congr_deriv;unfold source Z;simp only [Pi.neg_apply];ring

theorem radial_gauge_differentiable {a u:ℝ} (an:0≤a) (hot:a<3) (h:u∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (radialGauge a) u := by
  have D:DifferentiableAt ℝ (Tensor.regularizer a) u:=by unfold Tensor.regularizer;fun_prop
  have z:Z a u≠0:=(zero_mode_positive an hot (Ioo_subset_Icc_self h)).ne'
  have d:Tensor.regularizer a u≠0:=(Tensor.regularizer_positive hot (Ioo_subset_Icc_self h)).ne'
  have N:DifferentiableAt ℝ (source a) u:=by unfold source;fun_prop
  have Zc: DifferentiableAt ℝ (Z a) u:=(Z_derivative a u).differentiableAt
  have I:DifferentiableAt ℝ (primitive a) u:=(primitive_derivative an hot (Ioo_subset_Icc_self h)).differentiableAt
  have K:DifferentiableAt ℝ (kernel a) u:=N.div (D.mul (Zc.pow 2)) (mul_ne_zero d (pow_ne_zero 2 z))
  have R:DifferentiableAt ℝ (responseSlope a) u:=(I.const_mul (k a)).sub (Zc.mul K)
  apply ((black_derivative a u).differentiableAt.mul R).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with v hv;unfold radialGauge;rw [(gauge_derivative an hot (Ioo_subset_Icc_self hv)).deriv];rfl

theorem forced_maxwell {a u:ℝ} (an:0≤a) (hot:a<3) (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (radialGauge a) (1+4*a*u^2*A a u) u := by
  let g:=radialGauge a
  have G:HasDerivAt g (deriv g u) u:=(radial_gauge_differentiable an hot h).hasDerivAt
  have E:=gauge_derivative an hot (Ioo_subset_Icc_self h)
  have L:=((Z_derivative a u).fun_mul G).fun_add (((black_derivative a u).fun_mul E).const_mul (k a))
  have eq: (fun v:ℝ=>Z a v*g v+k a*(Tensor.black a v*A a v))=ᶠ[𝓝 u]
      (fun v:ℝ=> -(1-v)*source a v):=by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with v hv
    calc _=Tensor.black a v*(Z a v*deriv (A a) v+k a*A a v):=by unfold g radialGauge;ring
         _=_:=wronskian an hot (Ioo_subset_Icc_self hv)
  have H:=(L.congr_of_eventuallyEq eq.symm).unique (forced_source_primitive a u)
  change -k a*g u+Z a u*deriv g u+k a*(fSlope a u*A a u+Tensor.black a u*responseSlope a u)=Z a u at H
  have U:g u=Tensor.black a u*responseSlope a u:=by unfold g radialGauge;rw [E.deriv]
  apply G.congr_deriv;apply mul_left_cancel₀ (zero_mode_positive an hot (Ioo_subset_Icc_self h)).ne'
  rw [U] at H;linear_combination (norm:=ring) H-A a u*(zero_mode_equation an u)

theorem gauge_continuous {a:ℝ} (an:0≤a) (hot:a<3):Continuous (A a) := by
  have c:=clamped_continuous an hot
  have P:Continuous (primitive a):=continuous_iff_continuousAt.mpr fun u=>
    (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 u)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).continuousAt
  exact (show Continuous (fun u=> -Z a u) by unfold Z;fun_prop).mul P

theorem shift_derivative {a:ℝ} (an:0≤a) (hot:a<3) (u:ℝ):
    HasDerivAt (drag a) (u^2*A a u) u := by
  have c:Continuous (fun t:ℝ=>t^2*A a t):=(continuous_id.pow 2).mul (gauge_continuous an hot)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem interior_conservation {a u:ℝ} (an:0≤a) (hot:a<3) (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (gauss a) 0 u := by
  apply (((forced_maxwell an hot h).neg.fun_add ((shift_derivative an hot u).const_mul (4*a))).fun_add (hasDerivAt_id' u)).congr_deriv
  ring

/-- Horizon regularity is built into A. At the UV the normalizable
spatial metric mode (order u³ in j) vanishes in Landau frame. -/
theorem gauss_at_uv {a:ℝ} (an:0≤a) (hot:a<3):gauss a 0=absorption a:=by
  simp [gauss,radialGauge,Tensor.black,drag,boundary_slope an hot]

theorem flux_continuousOn {a:ℝ} (an:0≤a) (hot:a<3):ContinuousOn (gauss a) (Icc 0 1) := by
  have cc:=clamped_continuous an hot
  have P:Continuous (primitive a):=continuous_iff_continuousAt.mpr fun u=>
    (intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable 0 u)
      cc.aestronglyMeasurable.stronglyMeasurableAtFilter cc.continuousAt).continuousAt
  have f:Continuous (Tensor.black a):=by unfold Tensor.black;fun_prop
  have z:Continuous (Z a):=by unfold Z;fun_prop
  have d:Continuous (drag a):=continuous_iff_continuousAt.mpr fun u=>(shift_derivative an hot u).continuousAt
  have C:Continuous (fun u:ℝ=> -(Tensor.black a u*(k a*primitive a u-Z a u*clamped a u))+4*a*drag a u+u):=by fun_prop
  apply C.continuousOn.congr;intro u hu
  unfold gauss radialGauge;rw [(gauge_derivative an hot hu).deriv];unfold responseSlope clamped;dsimp only;rw [Tensor.clip_inside hu]

theorem conserved_through_horizon {a u:ℝ} (an:0≤a) (hot:a<3) (h:u∈Icc (0:ℝ) 1):
    gauss a u=absorption a := by
  have c:ContinuousOn (gauss a) (Icc 0 u):=(flux_continuousOn an hot).mono (Icc_subset_Icc_right h.2)
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.1 c
    (fun x hx=>interior_conservation an hot ⟨hx.1,hx.2.trans_le h.2⟩) (intervalIntegrable_const (c:=(0:ℝ)))
  simpa [gauss_at_uv an hot] using (sub_eq_zero.mp (by simpa using E.symm : gauss a u-gauss a 0=0))

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector
