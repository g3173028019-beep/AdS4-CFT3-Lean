import AdS4CFT3.HydroElectricRNDyonicEFBoundarySolution
/-!
# Exterior Schwarzschild current and the finite Brown--York energy readout

Removing the ingoing time shift from k subtracts f τ Z. Its derivative
removes exactly the Uζ term in the metric momentum equation. For a
Dirichlet metric source, the rescaled mixed extrinsic curvature then
tends to P, the uncharged Killing momentum, not to the heat flux until
the chemical work is removed.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
open Flow Stationary Membrane
namespace UV

def lapseSlope (h n b u:ℝ):ℝ:=3*mass h n b*(x h u)^2-Qn n b*(x h u)^3
def tortoise (h n b u:ℝ):ℝ:=∫w in h⁻¹..u,(f h n b w)⁻¹
def metric (h n b:ℝ) (v j E Z:ℂ) (u:ℝ):ℂ:=
  EF.metric h n b v j E Z u-(f h n b u:ℂ)*(tortoise h n b u:ℂ)*Z
def BY (h n b:ℝ) (v j E Z:ℂ) (u:ℝ):ℂ:=
  (komar h n b v j E u+((3*mass h n b-Qn n b*x h u:ℝ):ℂ)*metric h n b v j E Z u)/
    ((Real.sqrt (f h n b u):ℝ):ℂ)^3

theorem lapseDeriv {h:ℝ} (hp:0<h) (n b u:ℝ):HasDerivAt (f h n b) (lapseSlope h n b u) u:=by
  rw [funext (fun w=>quartic h n b w hp.ne')]
  have d:HasDerivAt (x h) (-1) u:=(hasDerivAt_id' u).const_sub _
  apply (((((d.fun_pow 3).const_mul _).const_sub 1)).fun_add ((d.fun_pow 4).const_mul _)).congr_deriv
  unfold lapseSlope;ring

theorem tortoise_derivative {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {u:ℝ} (hu:u∈Ioc 0 h⁻¹):
    HasDerivAt (tortoise h n b) ((f h n b u)⁻¹) u:=by
  have fpos {w:ℝ} (hw:w∈Ioc 0 h⁻¹):0<f h n b w:=mul_pos hw.1 (ell_pos hp hot ⟨hw.1.le,hw.2⟩)
  have C:Continuous (f h n b):=continuous_iff_continuousAt.mpr (fun w=>(lapseDeriv hp n b w).continuousAt)
  have c:ContinuousOn (fun w=>(f h n b w)⁻¹) [[h⁻¹,u]]:=by
    rw [uIcc_of_ge hu.2];apply C.continuousOn.inv₀
    intro w hw;exact (fpos ⟨hu.1.trans_le hw.1,hw.2⟩).ne'
  exact intervalIntegral.integral_hasDerivAt_right c.intervalIntegrable
    C.measurable.inv.aestronglyMeasurable.stronglyMeasurableAtFilter
    (C.continuousAt.inv₀ (fpos hu).ne')

theorem external_metric {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (E Z v:ℂ)
    (bal:balanced (entropy h) (temperature h n b) n b E Z v) {u:ℝ} (hu:u∈Ioc 0 h⁻¹):
    let j:=ohm n b E v;let H:=metric h n b v j E Z
    DifferentiableAt ℝ H u ∧ (f h n b u:ℂ)*deriv H u-(lapseSlope h n b u:ℂ)*H u=
      (x h u:ℂ)^2*komar h n b v j E u:=by
  let j:=ohm n b E v;have hx:u∈Icc 0 h⁻¹:=⟨hu.1.le,hu.2⟩
  have t:=(tortoise_derivative hp hot hu).ofReal_comp
  have a:=(lapseDeriv hp n b u).ofReal_comp
  have k:=(EF.metric_smooth hp hot v j E Z hx).hasDerivAt
  have d:=k.fun_sub ((a.fun_mul t).mul_const Z)
  have f0:(f h n b u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (mul_pos hu.1 (ell_pos hp hot hx)).ne'
  have m:=EF.metric_ode hp hot E Z v bal hx
  rw [a.deriv] at m
  refine ⟨d.differentiableAt,?_⟩;change _*(deriv (metric h n b v j E Z) u)-_*(metric h n b v j E Z u)=_
  change HasDerivAt (metric h n b v j E Z) _ u at d
  rw [d.deriv];unfold metric;push_cast
  dsimp only [j] at m ⊢
  linear_combination (norm:=field_simp [f0] <;>ring) m

theorem dirichlet {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ):
    metric h n b v j E Z h⁻¹=0 ∧
    Tendsto (metric h n b v j E Z) (𝓝 h⁻¹) (𝓝 0):=by
  have e:metric h n b v j E Z h⁻¹=0:=by simp [metric,(EF.metric_boundary hp hot v j E Z).2,tortoise]
  refine ⟨e,?_⟩
  have iu:(h⁻¹:ℝ)∈Ioc 0 h⁻¹:=⟨inv_pos.mpr hp,le_rfl⟩
  have s:=(EF.metric_smooth hp hot v j E Z ⟨iu.1.le,iu.2⟩).continuousAt
  have c:ContinuousAt (fun y:ℝ=>(f h n b y:ℂ)*(tortoise h n b y:ℂ)*Z) h⁻¹:=((lapseDeriv hp n b h⁻¹).ofReal_comp.continuousAt.mul
    (tortoise_derivative hp hot iu).ofReal_comp.continuousAt).mul continuousAt_const
  have d:ContinuousAt (metric h n b v j E Z) h⁻¹:=s.sub c
  rw [←e];exact d.tendsto

/-- Direct cutoff identity: the Brown--York quantity −2r³ δKᵗᵢ is
k'_Sch/(x²√f). Local counterterms proportional to the mixed identity
have zero variation in this component. -/
theorem cutoff_energy {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (E Z v:ℂ)
    (bal:balanced (entropy h) (temperature h n b) n b E Z v) {u:ℝ} (hu:u∈Ioo 0 h⁻¹):
    let j:=ohm n b E v
    deriv (metric h n b v j E Z) u/((x h u:ℂ)^2*(Real.sqrt (f h n b u):ℂ))=BY h n b v j E Z u:=by
  let j:=ohm n b E v;have d:=(external_metric hp hot E Z v bal ⟨hu.1,hu.2.le⟩).2
  have fp:0<f h n b u:=mul_pos hu.1 (ell_pos hp hot ⟨hu.1.le,hu.2.le⟩)
  have sp:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr fp).ne'
  have xp:=Complex.ofReal_ne_zero.mpr (sub_pos.mpr hu.2).ne'
  have sq:(Real.sqrt (f h n b u):ℂ)^2=(f h n b u:ℂ):=by exact_mod_cast Real.sq_sqrt fp.le
  dsimp only;unfold BY
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ xp) sp) (pow_ne_zero _ sp)).mpr
  try dsimp only [j] at d ⊢
  unfold lapseSlope at d;simp only [x] at d ⊢;push_cast at d ⊢
  linear_combination (norm:=ring) (Real.sqrt (f h n b u):ℂ)*d+
    (Real.sqrt (f h n b u):ℂ)*deriv (metric h n b v (ohm n b E v) E Z) u*sq

theorem boundary_energy {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ):
    BY h n b v j E Z h⁻¹=komar h n b v j E h⁻¹ ∧
    Tendsto (BY h n b v j E Z) (𝓝 h⁻¹) (𝓝 (komar h n b v j E h⁻¹)):=by
  have D:=dirichlet hp hot v j E Z
  have la: f h n b h⁻¹=1:=(endpoint_lapse hp n b).2.2.2.1
  have B:BY h n b v j E Z h⁻¹=komar h n b v j E h⁻¹:=by simp [BY,D.1,la]
  have k:ContinuousAt (komar h n b v j E) h⁻¹:=by unfold komar;fun_prop
  have c:ContinuousAt (fun u:ℝ=>((3*mass h n b-Qn n b*x h u:ℝ):ℂ)) h⁻¹:=by unfold x;fun_prop
  have m:ContinuousAt (metric h n b v j E Z) h⁻¹:=(by rw [ContinuousAt,D.1];exact D.2)
  have p:ContinuousAt (fun u:ℝ=>(Real.sqrt (f h n b u):ℂ)^3) h⁻¹:=by have df:=(lapseDeriv hp n b h⁻¹).continuousAt;fun_prop
  have z:ContinuousAt (BY h n b v j E Z) h⁻¹:=(k.add (c.mul m)).div p (by simp [la])
  exact ⟨B,by simpa only [B] using z.tendsto⟩

end UV
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
