import AdS4CFT3.HydroElectricRNVectorFrameReadout
import AdS4CFT3.PlanarKubo
/-!
# Nonzero-frequency homogeneous optical momentum from the actual metric wave

The electric zero-metric-source problem reconstructs an ingoing metric
shift j with j′(u)=ρu²ψ. We extract its mixed Brown--York momentum at
a finite cutoff. The arbitrary time derivative of the homogeneous metric
source cancels in Γʳₜₓ. Thus the coherent momentum pole underlying
thermoelectric response comes from the actual bulk metric in this channel.
Use h=L=g²=16πG=1; both signs of the charge are allowed.
-/
noncomputable section
set_option maxHeartbeats 345000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric
open AdS4CFT3.Graviton Vector.Driven.Momentum

def timeGamma (r U P H K dotH e:ℝ) (i j:I):ℝ:=
  let D:=rawJet r P 0 0 0 0 dotH K e
  (∑k,Vector.Flux.up r U H e 0 k*(D i k j+D j k i-D k i j))/2

theorem homogeneous_time_cancel (r U P H K dotH e:ℝ):
    timeGamma r U P H K dotH e 1 2=Vector.Driven.Momentum.gamma r U P 0 0 0 0 H K e 1 2 ∧
    timeGamma r U P H K dotH e 2 2=Vector.Driven.Momentum.gamma r U P 0 0 0 0 H K e 2 2:=by
  constructor <;>norm_num [timeGamma,Vector.Driven.Momentum.gamma,rawJet,Vector.Bulk.tx,Vector.Flux.up,Fin.sum_univ_four]

def shiftMetric (J:ℝ→ℝ) (r:ℝ):ℝ:=r^2*J (1/r)
def projection (a:ℝ) (J:ℝ→ℝ) (r:ℝ):ℝ:=
  let U:=Equation.background a 1;
  -2*r^3*deriv (mixedK r (U r) (deriv U r) 0 0 0 0 (shiftMetric J r) (deriv (shiftMetric J) r)) 0

theorem real_readout {a r:ℝ} (hot:a<3) (hr:1<r) {J:ℝ→ℝ} {d:ℝ} (s:HasDerivAt J d (1/r)):
    projection a J r= -r^2*d/Real.sqrt (Tensor.black a (1/r)) := by
  have rp:0<r:=lt_trans zero_lt_one hr
  have u:=Vector.Physical.comp_deriv rp.ne' 1
  have H:HasDerivAt (shiftMetric J) (2*r*J (1/r)-d) r:=by
    apply (((hasDerivAt_id' r).fun_pow 2).fun_mul (s.comp r u)).congr_deriv;simp only [Function.comp_apply];field_simp [rp.ne'] <;> ring
  let f:=Tensor.black a (1/r)
  have fp:0<f:=Tensor.black_positive hot ⟨(one_div_pos.mpr rp).le,(div_lt_one rp).mpr hr⟩
  have up:=Equation.exterior_positive hot zero_lt_one hr
  have S:Real.sqrt (Equation.background a 1 r)=r*Real.sqrt f:=by unfold Equation.background;rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq rp.le]
  unfold projection;dsimp only;rw [(true_normal_variation rp up ..).deriv,H.deriv,S]
  simp only [Vector.Driven.Momentum.slope,zero_div,zero_mul,mul_zero,sub_zero,zero_add,add_zero]
  unfold shiftMetric;change _= -r^2*d/Real.sqrt f
  field_simp [rp.ne',(Real.sqrt_pos_of_pos fp).ne'] <;>ring

def stress {a:ℝ} (an:0≤a) (hot:a<3) (ρ ω r:ℝ):ℂ:=
  let J:=DC.grav an hot ρ ω
  (projection a (fun u=>(J u).re) r:ℂ)+Complex.I*(projection a (fun u=>(J u).im) r:ℂ)

def complexProjection (a:ℝ) (J:ℝ→ℂ) (r:ℝ):ℂ:=
  (projection a (fun u=>(J u).re) r:ℂ)+Complex.I*(projection a (fun u=>(J u).im) r:ℂ)

theorem complex_readout {a r:ℝ} (hot:a<3) (hr:1<r) {J:ℝ→ℂ} {z:ℂ} (d:HasDerivAt J z (1/r)):
    complexProjection a J r= -(r:ℂ)^2*z/(Real.sqrt (Tensor.black a (1/r)):ℂ):=by
  have R:HasDerivAt (fun u=>(J u).re) z.re (1/r):=Complex.reCLM.hasFDerivAt.comp_hasDerivAt (1/r) d
  have Q:HasDerivAt (fun u=>(J u).im) z.im (1/r):=Complex.imCLM.hasFDerivAt.comp_hasDerivAt (1/r) d
  unfold complexProjection;rw [real_readout hot hr R,real_readout hot hr Q];push_cast
  linear_combination (norm:=ring) (-(r:ℂ)^2/(Real.sqrt (Tensor.black a (1/r)):ℂ))*(Complex.re_add_im z)

theorem momentum_at_radius {a r:ℝ} (an:0≤a) (hot:a<3) (hr:1<r) (ρ ω:ℝ):
    stress an hot ρ ω r= -(ρ:ℂ)*DC.psi an hot ω (1/r)/(Real.sqrt (Tensor.black a (1/r)):ℂ):=by
  change complexProjection a (DC.grav an hot ρ ω) r=_
  rw [complex_readout hot hr (DC.gravD an hot ρ ω (1/r))]
  have rp:0<r:=lt_trans zero_lt_one hr
  have fp:=Tensor.black_positive hot (u:=1/r) ⟨(one_div_pos.mpr rp).le,(div_lt_one rp).mpr hr⟩
  have n:((Real.sqrt (Tensor.black a (1/r)):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos fp).ne'
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr rp.ne',n] <;>ring

theorem optical_metric_trace {a:ℝ} (an:0≤a) (hot:a<3) (ρ ω:ℝ):
    Tendsto (stress an hot ρ ω) atTop (𝓝 (-(ρ:ℂ)*DC.source an hot ω)):=by
  have G:=Vector.Physical.toward_boundary (1:ℝ)
  have v:DC.psi an hot ω 0=DC.source an hot ω:=by simp [DC.psi,DC.reducedMode,DC.source]
  have P:Tendsto (fun r:ℝ=>DC.psi an hot ω (1/r)) atTop (𝓝 (DC.source an hot ω)):=by
    rw [←v];exact (DC.psiC an hot ω).continuousAt.tendsto.comp G
  have C:Continuous (Tensor.black a):=by unfold Tensor.black;fun_prop
  have B:Tendsto (fun r:ℝ=>Tensor.black a (1/r)) atTop (𝓝 1):=by simpa [Tensor.black,Function.comp_def] using (C.tendsto 0).comp G
  have S:Tendsto (fun r:ℝ=>(Real.sqrt (Tensor.black a (1/r)):ℂ)) atTop (𝓝 1):=by
    have R:=Real.continuous_sqrt.continuousAt.tendsto.comp B
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp R
  have J:=(P.const_mul (-(ρ:ℂ))).div S one_ne_zero
  simp only [div_one] at J;apply J.congr';filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  exact (momentum_at_radius an hot hr ρ ω).symm

end AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric
