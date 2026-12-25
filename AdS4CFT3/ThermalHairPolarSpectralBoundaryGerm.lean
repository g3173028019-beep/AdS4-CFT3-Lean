import AdS4CFT3.ThermalHairPolarUVExteriorJet
import AdS4CFT3.ThermalHairPolarUVTruePencil

/-!
# True polar boundary source germ from finite-hair geometry and incoming data

The cutoff, finite-frequency disk and radial error envelopes are
*constructed* rather than uniformly assumed. One cutoff works on the
whole disk, and all finite radii there see the same exterior solution.
The result identifies a holomorphic compact metric drive and logarithmic
BF slope and renormalized finite part. The mixed source is therefore
analytic for every frequency-independent Robin slope. The construction
is not a proof that all complex frequencies have nonzero source pencil.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real FiniteTransfer UniformBoundary
open scoped Topology

variable {a g : ℝ} {d s Z φ p : ℝ→ℝ}

def RealExterior.propagated (H : RealExterior a d s Z φ p g) (γ lam : ℝ) (v : ℂ→Cell)
    (z : ℂ) (r : ℝ) :=physicalState r (H.chart.solution γ lam z (v z) r)

theorem RealExterior.finite_wave_analytic (H : RealExterior a d s Z φ p g) (γ lam : ℝ) {v : ℂ→Cell}
    {z : ℂ} (j : AnalyticAt ℂ v z) {r : ℝ} (ar : a≤r) :
    AnalyticAt ℂ (fun w=>H.propagated γ lam v w r) z :=
  physicalState_analytic (H.chart.finite_analytic γ lam j ar) r

theorem RealExterior.construct_window (H : RealExterior a d s Z φ p g) (F : GeometricRates d s Z φ p)
    (γ lam : ℝ) {v : ℂ→Cell} {z₀ : ℂ} (j : AnalyticAt ℂ v z₀) :
    ∃ε : ℝ,0<ε ∧ ∃c M L : ℝ,a<c ∧
      WindowFlow (Metric.ball z₀ ε) c M L (actualGeo d s Z φ p g) γ lam (H.propagated γ lam v) ∧
      ∀r : ℝ,a≤r → DifferentiableOn ℂ (fun w=>H.propagated γ lam v w r) (Metric.ball z₀ ε) := by
  obtain ⟨M,m,w⟩:=finite_hair_all_bounded_frequencies F g γ lam (‖z₀‖+1)
  obtain ⟨b,B⟩:=eventually_atTop.mp w
  let c:=max (max (max 1 a) b) (2*M)+1
  have big:max (max (max 1 a) b) (2*M)<c:=lt_add_one _
  have rc:a<c:=((le_max_right 1 a).trans ((le_max_left _ b).trans (le_max_left _ _))).trans_lt big
  have c1:1<c:=((le_max_left 1 a).trans ((le_max_left _ b).trans (le_max_left _ _))).trans_lt big
  have bc:b<c:=((le_max_right _ b).trans (le_max_left _ _)).trans_lt big
  have mc:2*M<c:=(le_max_right _ _).trans_lt big
  let Y:=H.propagated γ lam v
  let L:=‖Y z₀ c‖+1
  have jy:AnalyticAt ℂ (fun z=>Y z c) z₀:=H.finite_wave_analytic γ lam j rc.le
  have yn:∀ᶠ z in 𝓝 z₀,‖Y z c‖<L:=jy.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
  have zb:∀ᶠ z in 𝓝 z₀,‖z‖<‖z₀‖+1:=continuous_norm.continuousAt.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨ε,ep,E⟩:=Metric.mem_nhds_iff.mp ((yn.and zb).and j.eventually_analyticAt)
  refine ⟨ε,ep,c,M,L,rc,?_,?_⟩
  · constructor
    · exact c1
    · exact m
    · exact (div_le_iff₀ (zero_lt_one.trans c1)).mpr (by linarith)
    · intro z h;exact (E h).1.1.le
    · intro z h r cr;exact B r (bc.le.trans cr) z (E h).1.2.le
    · intro z h r cr
      have eq:=exterior_uv_equation H.chart γ lam z (v z) (rc.trans_le cr)
      dsimp only at eq
      rw [H.uv_identity] at eq;exact eq
  · intro r ar z h;exact (H.finite_wave_analytic γ lam (E h).2 ar).differentiableAt.differentiableWithinAt

theorem RealExterior.true_boundary_germ (H : RealExterior a d s Z φ p g) (F : GeometricRates d s Z φ p)
    (γ lam : ℝ) {v : ℂ→Cell} {z₀ : ℂ} (j : AnalyticAt ℂ v z₀) (κ : ℂ) :
    let y:=H.propagated γ lam v
    AnalyticAt ℂ (terminal (angularTrace y)) z₀ ∧ AnalyticAt ℂ (terminal (slopeTrace y)) z₀ ∧
    AnalyticAt ℂ (terminal (valueTrace y)) z₀ ∧
    AnalyticAt ℂ (fun z=>κ*terminal (slopeTrace y) z-terminal (valueTrace y) z) z₀ := by
  obtain ⟨ε,ep,c,M,L,ac,W,h⟩:=H.construct_window F γ lam j
  apply W.holomorphic_sources Metric.isOpen_ball _ κ (Metric.mem_ball_self ep)
  filter_upwards [eventually_ge_atTop a] with r ar using h r ar

theorem RealExterior.germ_frequency_derivatives (H : RealExterior a d s Z φ p g) (F : GeometricRates d s Z φ p)
    (γ lam : ℝ) {v : ℂ→Cell} {z₀ : ℂ} (j : AnalyticAt ℂ v z₀) :
    let y:=H.propagated γ lam v
    ∃ε : ℝ,0<ε ∧
      TendstoLocallyUniformlyOn (fun r=>deriv (slopeTrace y r)) (deriv (terminal (slopeTrace y))) atTop (Metric.ball z₀ ε) ∧
      TendstoLocallyUniformlyOn (fun r=>deriv (valueTrace y r)) (deriv (terminal (valueTrace y))) atTop (Metric.ball z₀ ε) := by
  obtain ⟨ε,ep,c,M,L,ac,W,h⟩:=H.construct_window F γ lam j
  let y:=H.propagated γ lam v
  have dss (r : ℝ) (ar : a≤r) (i : Fin 5) : DifferentiableOn ℂ (fun z=>y z r i) (Metric.ball z₀ ε):=
    fun z p=>(differentiableWithinAt_pi.mp (h r ar z p)) i
  refine ⟨ε,ep,(W.common_momentum.spectral_limit Metric.isOpen_ball ?_).2,(W.common_value.spectral_limit Metric.isOpen_ball ?_).2⟩
  · filter_upwards [eventually_ge_atTop a] with r ar using (dss r ar 4).const_mul _
  · filter_upwards [eventually_ge_atTop a] with r ar using
      ((dss r ar 3).const_mul _).sub (((dss r ar 4).const_mul _).const_mul _)

#print axioms RealExterior.true_boundary_germ
#print axioms RealExterior.germ_frequency_derivatives
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
