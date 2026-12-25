import AdS4CFT3.ThermalHairPolarSpectralStressCoordinates
import AdS4CFT3.ThermalHairPolarSpectralBoundaryGerm
import AdS4CFT3.ThermalHairPolarSpectralStrongBF
import AdS4CFT3.ThermalHairPolarSourceWork

/-!
# Holomorphic mixed-index Brown–York amplitudes of the finite-hair polar wave

The angular shape, true second momentum, pressure and energy use a
single solution. Energy is obtained from the physical trace, not from
dividing the time constraint by frequency. The Legendre contact shifts
pressure by +C and energy by −C. Consequently the local response germ
exists also at z=0 as an incoming-column readout; this does not rule out
a zero of the source-normalizing determinant at zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real FiniteTransfer UniformBoundary
open scoped Topology

structure BoundaryChannels where
  m : ℂ→ℂ
  h : ℂ→ℂ
  j : ℂ→ℂ
  alpha : ℂ→ℂ
  beta : ℂ→ℂ

def channels (D S : ℝ→ℝ) (y : ℂ→ℝ→Cell) : BoundaryChannels :=
  ⟨terminal (angularTrace y),terminal (shearCut y),terminal (momentumCut D S y),terminal (slopeTrace y),terminal (valueTrace y)⟩

structure BoundaryChannels.IsAnalyticAt (U : BoundaryChannels) (z₀ : ℂ) : Prop where
  m : AnalyticAt ℂ U.m z₀
  h : AnalyticAt ℂ U.h z₀
  j : AnalyticAt ℂ U.j z₀
  alpha : AnalyticAt ℂ U.alpha z₀
  beta : AnalyticAt ℂ U.beta z₀

theorem RealExterior.five_counterterm_channels {a g γ lam : ℝ} {D S Z φ p : ℝ→ℝ}
    (H : RealExterior a D S Z φ p g) (E : ArealDensity a γ D S Z p) (F : GeometricRates D S Z φ p)
    {v : ℂ→Cell} {z₀ : ℂ} (j : AnalyticAt ℂ v z₀) :
    let Y:=H.propagated γ lam v;let U:=channels D S Y
    U.IsAnalyticAt z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      Tendsto (fun r : ℝ=>(r:ℂ)^2*Y z r 1-2*z*(r:ℂ)*U.m z) atTop (𝓝 (U.j z)) ∧
      Tendsto (fun r=>shearCut Y r z) atTop (𝓝 (U.h z)) := by
  let Y:=H.propagated γ lam v;let q:=actualGeo D S Z φ p g
  obtain ⟨ε,ep,c,M,L,ac,W,ph⟩:=H.construct_window F γ lam j
  let Ω:=Metric.ball z₀ ε;have z0:z₀∈Ω:=Metric.mem_ball_self ep
  have fin:∀ᶠ r in atTop,DifferentiableOn ℂ (fun z=>Y z r) Ω:=(eventually_ge_atTop a).mono (fun r h=>ph r h)
  let T:=ε+‖z₀‖
  have win (z : ℂ) (hz : z∈Ω):‖z‖≤T:=by
    have d:‖z-z₀‖<ε:=by simpa only [Ω,Metric.mem_ball,dist_eq_norm] using hz
    calc ‖z‖=‖(z-z₀)+z₀‖:=by rw [sub_add_cancel]
         _ ≤ ‖z-z₀‖+‖z₀‖:=norm_add_le ..
         _ ≤ _:=add_le_add d.le le_rfl
  have x0:∀ᶠ r : ℝ in atTop,q r 0=(r:ℂ)⁻¹:=Eventually.of_forall (fun _=>rfl)
  obtain ⟨d,B,cd,N⟩:=W.metric_window (F.normalized_decay g).1 x0 T win
  obtain ⟨b,K,_,_,P⟩:=true_momentum_normal E F W T win cd N
  have s:=N.holomorphic_shear Metric.isOpen_ball fin z0
  have t:=momentum_holomorphic P Metric.isOpen_ball fin z0
  obtain ⟨m,α,β,_⟩:=H.true_boundary_germ F γ lam j 0
  refine ⟨⟨m,s.1,t.1,α,β⟩,?_⟩
  filter_upwards [Metric.ball_mem_nhds z₀ ep] with z inZ
  exact ⟨actual_coordinate_momentum E F N P inZ,N.shear.has_limit inZ⟩

def BoundaryChannels.sigma (U : BoundaryChannels) (z : ℂ):=U.h z/2
def BoundaryChannels.current (U : BoundaryChannels) (z : ℂ):= -(U.j z+z*U.h z)/2
def BoundaryChannels.betaAt (U : BoundaryChannels) (μ : ℝ) (z : ℂ):=U.beta z+(Real.log μ:ℂ)*U.alpha z
def BoundaryChannels.source (U : BoundaryChannels) (κ : ℂ) (μ : ℝ) (z : ℂ):=κ*U.alpha z-U.betaAt μ z

def BoundaryChannels.dirFields (U : BoundaryChannels) (γ lam A B : ℂ) (μ : ℝ) (z : ℂ) : Cell :=
  let P:=dirichletPressure γ lam B z (U.h z) (U.j z) (U.alpha z)
  let trace:=2*γ*(A*U.alpha z+(3/2)*(B*U.alpha z+A*U.betaAt μ z))
  pack (U.sigma z) (U.current z) P (2*P-trace) (scalarDensity B (U.m z) (U.betaAt μ z))

def BoundContact (γ κ A B α β : ℂ) :=2*γ*((κ*A-B)*α-A*β)
def BoundaryChannels.mixFields (U : BoundaryChannels) (γ lam A B κ : ℂ) (μ : ℝ) (z : ℂ) : Cell :=
  let D:=U.dirFields γ lam A B μ z
  let C:=BoundContact γ κ A B (U.alpha z) (U.betaAt μ z)
  pack (D 0) (D 1) (D 2+C) (D 3-C) (scalarDensity A (U.m z) (U.alpha z))

theorem BoundaryChannels.scheme_stress (U : BoundaryChannels) (γ lam A B κ : ℂ) (μ : ℝ) (z : ℂ) :
    let G:=U.mixFields γ lam A B κ μ z
    G 2=(1+lam/2)*U.sigma z-z*U.current z+2*γ*A*U.source κ μ z ∧
    -G 3+2*G 2=2*γ*(A*U.alpha z+(3/2)*((κ*A-B)*U.alpha z+A*U.source κ μ z)) := by
  dsimp [BoundaryChannels.mixFields,BoundaryChannels.dirFields,BoundContact,BoundaryChannels.source,
    BoundaryChannels.sigma,BoundaryChannels.current,dirichletPressure,metricPressure,pack]
  constructor <;> ring

theorem BoundaryChannels.all_stress_analytic {U : BoundaryChannels} {z₀ : ℂ} (H : U.IsAnalyticAt z₀)
    (γ lam A B κ : ℂ) (μ : ℝ) :
    AnalyticAt ℂ (U.dirFields γ lam A B μ) z₀ ∧ AnalyticAt ℂ (U.mixFields γ lam A B κ μ) z₀ ∧
    AnalyticAt ℂ (U.source κ μ) z₀ := by
  obtain ⟨m,h,j,α,β⟩:=H
  have d:AnalyticAt ℂ (U.dirFields γ lam A B μ) z₀:=by
    apply ContDiffAt.analyticAt;apply contDiffAt_pi.mpr;intro i;fin_cases i <;>
      dsimp [BoundaryChannels.dirFields,BoundaryChannels.sigma,BoundaryChannels.current,BoundaryChannels.betaAt,dirichletPressure,metricPressure,scalarDensity,pack] <;>
      exact (by fun_prop : AnalyticAt ℂ _ z₀).contDiffAt
  have p (i : Fin 5):AnalyticAt ℂ (fun z=>U.dirFields γ lam A B μ z i) z₀:=
    ((ContinuousLinearMap.proj i : Cell→L[ℂ]ℂ).analyticAt _).comp d
  refine ⟨d,?_,?_⟩
  · apply ContDiffAt.analyticAt;apply contDiffAt_pi.mpr;intro i;fin_cases i <;> dsimp [BoundaryChannels.mixFields,BoundContact,BoundaryChannels.betaAt,scalarDensity,pack] <;>
      exact (by fun_prop : AnalyticAt ℂ _ z₀).contDiffAt
  · unfold BoundaryChannels.source BoundaryChannels.betaAt;fun_prop

#print axioms RealExterior.five_counterterm_channels
#print axioms BoundaryChannels.all_stress_analytic
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
