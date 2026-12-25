import AdS4CFT3.DiskQESAngularWeakFourierMomentAE
import AdS4CFT3.DiskQESAngularPeriodicWeakHeightOperator
import AdS4CFT3.DiskQESAngularWeakModalPhysicalODE

/-!
# Actual scalar weak ODE for arbitrary measured L² state height force
Let F be the actual supplied bulk entropy height force as
a genuine L² class. The completed periodic height adjoint
response u satisfies ⟨u,w⟩=⟨F,height(w)⟩ for all
physical periodic weak trials. Projection onto actual
compact real phase tests gives the true scalar equation
(p v′)′=q² w v−F_q in distributions, for every nonnegative
integer q and phase. The source need not be continuous
or compactly supported, and no state spectral ansatz is
assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_state_height_force_modal_weak_ode {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) (F : DiskGradientL2)
    {η : ℝ→ℝ} (E : ContDiff ℝ 2 η) {a b : ℝ} (A : 0<a) (B : b<1)
    (K : ∀t∉Icc a b,η t=0) (q : ℕ) (β : ℝ):
    let u:=periodicHeightForce H P F
    let z:=periodicHeightOperator H P u
    (∫t in Ioo (0:ℝ) 1,radialWeight t*weakPointwiseCosMoment (weakUnweightedR u.1) q β t*deriv η t)+
      (q:ℝ)^2*(∫t in Ioo (0:ℝ) 1,angularWeight t*weakPointwiseCosMoment z q β t*η t)=
      ∫t in Ioo (0:ℝ) 1,weakPointwiseCosMoment F q β t*η t := by
  dsimp only
  let u:=periodicHeightForce H P F
  let z:=periodicHeightOperator H P u
  let g:=compactPhaseTrial q β η
  obtain ⟨G,Q⟩:=compact_phase_trial_physical E A B K q β
  let v:periodicPhysicalClosure H P:=⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩
  have L:=periodic_height_force_pair H P F v
  change inner ℝ u.1 (diskEnergyVector G)=inner ℝ F (periodicHeightOperator H P v) at L
  rw [real_inner_comm (diskEnergyVector G) u.1,←weak_unweighted_cross_actual_graph G u.1,
    periodic_height_operator_actual H P G Q] at L
  have L0:=actual_L2_inner_real (Lp.memLp F) (physical_graph_height_memLp G)
  rw [Lp.toLp_coeFn] at L0
  change inner ℝ F (diskPhysicalHeightL2 G)=∫x,F x*measuredGraphHeight g x ∂diskMeasure at L0
  rw [L0] at L
  let r:=fun x:ℝ×ℝ=>radialWeight x.1*weakUnweightedR u.1 x*measuredGraphR g x
  let w:=fun x:ℝ×ℝ=>angularWeight x.1*weakUnweightedA u.1 x*measuredGraphA g x
  let f:=fun x:ℝ×ℝ=>F x*measuredGraphHeight g x
  have IR:Integrable r diskMeasure:=weak_radial_current_work_integrable u.1 G
  have IA:Integrable w diskMeasure:=weak_angular_current_work_integrable u.1 G
  have IF:Integrable f diskMeasure:=(Lp.memLp F).integrable_mul (physical_graph_height_memLp G)
  have C:(fun x=>fullCross (measuredGraphR g) (measuredGraphA g) (weakUnweightedR u.1) (weakUnweightedA u.1) x)=
      fun x=>r x+w x:=by funext x;unfold fullCross crossDensity r w;ring
  rw [C,integral_add IR IA] at L
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioc (0:ℝ) (2*π))
  have I0:Integrable r (μ.prod ν):=IR
  have I1:Integrable w (μ.prod ν):=IA
  have I2:Integrable f (μ.prod ν):=IF
  change (∫x,r x ∂μ.prod ν)+(∫x,w x ∂μ.prod ν)=∫x,f x ∂μ.prod ν at L
  rw [integral_prod _ I0,integral_prod _ I1,integral_prod _ I2] at L
  have R0:(fun t=>∫φ,r (t,φ) ∂ν)=fun t=>radialWeight t*weakPointwiseCosMoment (weakUnweightedR u.1) q β t*deriv η t:=by
    funext t
    unfold weakPointwiseCosMoment ν
    rw [mul_comm (radialWeight t) _,←integral_mul_const,←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun φ=>by
      change radialWeight t*weakUnweightedR u.1 (t,φ)*graphRadial (compactPhaseTrial q β η) t φ=
        (weakUnweightedR u.1 (t,φ)*cos ((q:ℝ)*φ+β))*radialWeight t*deriv η t
      rw [compact_phase_radial E]
      unfold phaseModeR
      ring
  have A0:(fun t=>∫φ,w (t,φ) ∂ν)=fun t=>-(q:ℝ)*angularWeight t*η t*weakPointwiseSinMoment (weakUnweightedA u.1) q β t:=by
    funext t
    unfold weakPointwiseSinMoment ν
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun φ=>by
      change angularWeight t*weakUnweightedA u.1 (t,φ)*graphAngular (compactPhaseTrial q β η) t φ=
        -(q:ℝ)*angularWeight t*η t*(weakUnweightedA u.1 (t,φ)*sin ((q:ℝ)*φ+β))
      rw [compact_phase_angular]
      unfold phaseModeA
      ring
  have A1:(fun t=>-(q:ℝ)*angularWeight t*η t*weakPointwiseSinMoment (weakUnweightedA u.1) q β t)=ᵐ[μ]
      fun t=>(q:ℝ)^2*(angularWeight t*weakPointwiseCosMoment z q β t*η t):=by
    filter_upwards [actual_periodic_angular_moment_ae H P u.2 q β] with t T
    change weakPointwiseSinMoment (weakUnweightedA u.1) q β t=-(q:ℝ)*weakPointwiseCosMoment z q β t at T
    rw [T]
    ring
  have F0:(fun t=>∫φ,f (t,φ) ∂ν)=fun t=>weakPointwiseCosMoment F q β t*η t:=by
    funext t
    unfold weakPointwiseCosMoment ν
    rw [←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun φ=>by unfold f measuredGraphHeight g compactPhaseTrial;ring
  rw [R0,A0,integral_congr_ae A1,integral_const_mul,F0] at L
  exact L

#print axioms actual_state_height_force_modal_weak_ode
end AdS4CFT3.DiskQES.Angular
