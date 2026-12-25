import AdS4CFT3.DiskQESAngularWeakPhysicalCurrentWork
import AdS4CFT3.DiskQESAngularCubicModeMoments
import AdS4CFT3.DiskQESAngularWeakFourierHeightMoments
import AdS4CFT3.DiskQESAngularWeakRadialHeightMoment
import AdS4CFT3.DiskQESAngularInfiniteCubicGreenMeasure
import AdS4CFT3.DiskQESAngularPeriodicWeakCubicPhysicalPDE

/-!
# Physical first-order radial Sturm–Liouville system of the full weak correction

The reconstructed height cosine moments and their true
radial derivative moments obey an actual one-dimensional
weak first-order system. Angular integration by parts
uses the true full-circle seam, not an imposed Fourier
ansatz. The radial forcing is the genuine mean nonlinear
current; the angular forcing is its sine moment. This is
the exact weak modal ODE for every integer q and phase
even when the whole correcting graph is only known in
the complete periodic energy space.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem compact_angular_weight_amplitude_continuous {η : ℝ→ℝ} (E : Continuous η)
    {a b : ℝ} (A : 0<a) (B : b<1) (K : ∀t∉Icc a b,η t=0):
    Continuous (fun t=>angularWeight t*η t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases T:t∈Icc a b
  · exact (jacobi_angular_weight_d ⟨A.trans_le T.1,T.2.trans_lt B⟩).continuousAt.mul E.continuousAt
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds T] with x X
    rw [K x X,mul_zero]

theorem weak_periodic_mode_angular_work_height {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P)
    {η : ℝ→ℝ} (E : ContDiff ℝ 2 η) {a b : ℝ} (A : 0<a) (B : b<1) (K : ∀t∉Icc a b,η t=0)
    (n : ℕ) (α : ℝ):
    let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
    let g:=compactPhaseTrial n α η
    (∫x,angularWeight x.1*weakUnweightedA u x*measuredGraphA g x ∂diskMeasure)=
      (n:ℝ)^2*(∫x,angularWeight x.1*η x.1*z x*cos ((n:ℝ)*x.2+α) ∂diskMeasure) := by
  dsimp only
  let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
  let g:=compactPhaseTrial n α η
  let wη:=fun t=>angularWeight t*η t
  have W:=compact_angular_weight_amplitude_continuous E.continuous A B K
  have T:=periodic_sine_actual_weak_test W n α
  have L:=periodic_reconstructed_height_angular_full_weak_derivative H P U T
  have I:(fun x=>angularWeight x.1*weakUnweightedA u x*measuredGraphA g x)=
      fun x=>-(n:ℝ)*(weakUnweightedA u x*periodicSineTest wη n α x):=by
    funext x
    unfold measuredGraphA g
    rw [compact_phase_angular];unfold phaseModeA periodicSineTest wη;ring
  have J:(fun x=>z x*periodicSineTestDerivative wη n α x)=
      fun x=>(n:ℝ)*(angularWeight x.1*η x.1*z x*cos ((n:ℝ)*x.2+α)):=by
    funext x;unfold periodicSineTestDerivative wη;ring
  change (∫x,z x*periodicSineTestDerivative wη n α x ∂diskMeasure)+(∫x,weakUnweightedA u x*periodicSineTest wη n α x ∂diskMeasure)=0 at L
  rw [J,integral_const_mul] at L
  change (∫x,angularWeight x.1*weakUnweightedA u x*measuredGraphA g x ∂diskMeasure)=(n:ℝ)^2*(∫x,angularWeight x.1*η x.1*z x*cos ((n:ℝ)*x.2+α) ∂diskMeasure)
  rw [I,integral_const_mul]
  nlinarith only [congrArg (fun x:ℝ=>(n:ℝ)*x) L]

theorem actual_weak_modal_first_order_jacobi {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {η : ℝ→ℝ} (E : ContDiff ℝ 2 η) {a b : ℝ} (A : 0<a) (S : b<1) (K : ∀t∉Icc a b,η t=0)
    (n : ℕ) (α : ℝ):
    let u:=periodicCubicWeakCorrection H P B0 D
    let U : u∈periodicPhysicalClosure H P:=(periodicPhysicalClosure H P).starProjection_apply_mem _
    let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
    (∫t in Ioo (0:ℝ) 1,radialWeight t*weakPointwiseCosMoment (weakUnweightedR u) n α t*deriv η t)-
      (∫t in Ioo (0:ℝ) 1,cubicSourceRadialCosMoment h n α t*deriv η t)+
      (n:ℝ)^2*(∫t in Ioo (0:ℝ) 1,angularWeight t*weakPointwiseCosMoment z n α t*η t)+
      (n:ℝ)*(∫t in Ioo (0:ℝ) 1,cubicSourceAngularSinMoment h n α t*η t)=0 := by
  dsimp only
  let u:=periodicCubicWeakCorrection H P B0 D
  have U:u∈periodicPhysicalClosure H P:=(periodicPhysicalClosure H P).starProjection_apply_mem _
  let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
  let g:=compactPhaseTrial n α η
  obtain ⟨G,Q⟩:=compact_phase_trial_physical E A S K n α
  have L:=(periodic_cubic_physical_weak_divergence H P G Q B0 D).2
  let rr:=fun x:ℝ×ℝ=>radialWeight x.1*weakUnweightedR u x*measuredGraphR g x
  let ra:=fun x:ℝ×ℝ=>angularWeight x.1*weakUnweightedA u x*measuredGraphA g x
  let sr:=fun x:ℝ×ℝ=>physicalCubicRadialCurrent h x.1 x.2*measuredGraphR g x
  let sa0:=fun x:ℝ×ℝ=>physicalCubicAngularCurrent h x.1 x.2*measuredGraphA g x
  have IR:Integrable rr diskMeasure:=weak_radial_current_work_integrable u G
  have IA:Integrable ra diskMeasure:=weak_angular_current_work_integrable u G
  have JR:Integrable sr diskMeasure:=physical_cubic_radial_work_integrable H G B0 D
  have JA:Integrable sa0 diskMeasure:=physical_cubic_angular_work_integrable H G B0 D
  have X:(fun x=>weakCubicRadialFlux h u x*measuredGraphR g x+
      weakCubicAngularFlux h u x*measuredGraphA g x)=fun x=>
      (radialWeight x.1*weakUnweightedR u x*measuredGraphR g x-physicalCubicRadialCurrent h x.1 x.2*measuredGraphR g x)+
      (angularWeight x.1*weakUnweightedA u x*measuredGraphA g x-physicalCubicAngularCurrent h x.1 x.2*measuredGraphA g x):=by
    funext x;unfold weakCubicRadialFlux weakCubicAngularFlux physicalCubicRadialCurrent physicalCubicAngularCurrent
      linearRadial linearAngular measuredGraphR measuredGraphA;ring
  rw [X] at L
  change (∫x,(rr-sr) x+(ra-sa0) x ∂diskMeasure)=0 at L
  rw [integral_add (IR.sub JR) (IA.sub JA)] at L
  change (∫x,rr x-sr x ∂diskMeasure)+(∫x,ra x-sa0 x ∂diskMeasure)=0 at L
  rw [integral_sub IR JR,integral_sub IA JA] at L
  change (∫x,rr x ∂diskMeasure)-(∫x,sr x ∂diskMeasure)+
    ((∫x,angularWeight x.1*weakUnweightedA u x*measuredGraphA g x ∂diskMeasure)-(∫x,sa0 x ∂diskMeasure))=0 at L
  rw [weak_periodic_mode_angular_work_height H P U E A S K n α] at L
  have Y:Integrable (fun x=>angularWeight x.1*η x.1*z x*cos ((n:ℝ)*x.2+α)) diskMeasure:=by
    have F:Continuous (fun x:ℝ×ℝ=>angularWeight x.1*η x.1*cos ((n:ℝ)*x.2+α)):=
      (((compact_angular_weight_amplitude_continuous E.continuous A S K).comp continuous_fst).mul (by fun_prop))
    apply ((Lp.memLp z).integrable_mul (continuous_chart_test_memLp F)).congr
    exact ae_of_all _ fun x=>by change z x*(angularWeight x.1*η x.1*cos ((n:ℝ)*x.2+α))=_;ring
  have J0:(∫x,physicalCubicAngularCurrent h x.1 x.2*measuredGraphA g x ∂diskMeasure)=
      -(n:ℝ)*(∫x,physicalCubicAngularCurrent h x.1 x.2*η x.1*sin ((n:ℝ)*x.2+α) ∂diskMeasure):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change physicalCubicAngularCurrent h x.1 x.2*graphAngular (compactPhaseTrial n α η) x.1 x.2=
        -(n:ℝ)*(physicalCubicAngularCurrent h x.1 x.2*η x.1*sin ((n:ℝ)*x.2+α))
      rw [compact_phase_angular];unfold phaseModeA;ring
  change (∫x,rr x ∂diskMeasure)-(∫x,sr x ∂diskMeasure)+((n:ℝ)^2*(∫x,angularWeight x.1*η x.1*z x*cos ((n:ℝ)*x.2+α) ∂diskMeasure)-(∫x,physicalCubicAngularCurrent h x.1 x.2*measuredGraphA g x ∂diskMeasure))=0 at L
  rw [J0] at L
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioc (0:ℝ) (2*π))
  let wr:=fun x:ℝ×ℝ=>radialWeight x.1*weakUnweightedR u x*measuredGraphR g x
  let yh:=fun x:ℝ×ℝ=>angularWeight x.1*η x.1*z x*cos ((n:ℝ)*x.2+α)
  let sa:=fun x:ℝ×ℝ=>physicalCubicAngularCurrent h x.1 x.2*η x.1*sin ((n:ℝ)*x.2+α)
  have IR0:Integrable wr (μ.prod ν):=IR
  have JR0:Integrable sr (μ.prod ν):=JR
  have Y0:Integrable yh (μ.prod ν):=Y
  have L0:(∫x,wr x ∂μ.prod ν)-(∫x,sr x ∂μ.prod ν)+(n:ℝ)^2*(∫x,yh x ∂μ.prod ν)+
      (n:ℝ)*(∫x,sa x ∂μ.prod ν)=0:=by
    change (∫x,wr x ∂μ.prod ν)-(∫x,sr x ∂μ.prod ν)+((n:ℝ)^2*(∫x,yh x ∂μ.prod ν)-
      (-(n:ℝ)*(∫x,sa x ∂μ.prod ν)))=0 at L
    linarith only [L]
  rw [integral_prod _ IR0,integral_prod _ JR0,integral_prod _ Y0] at L0
  change (∫t in Ioo (0:ℝ) 1,∫φ in Ioc (0:ℝ) (2*π),radialWeight t*weakUnweightedR u (t,φ)*measuredGraphR g (t,φ))-
      (∫t in Ioo (0:ℝ) 1,∫φ in Ioc (0:ℝ) (2*π),physicalCubicRadialCurrent h t φ*measuredGraphR g (t,φ))+
      (n:ℝ)^2*(∫t in Ioo (0:ℝ) 1,∫φ in Ioc (0:ℝ) (2*π),angularWeight t*η t*z (t,φ)*cos ((n:ℝ)*φ+α))+
      (n:ℝ)*(∫x,sa x ∂μ.prod ν)=0 at L0
  have E0:(fun t=>∫φ in Ioc (0:ℝ) (2*π),radialWeight t*weakUnweightedR u (t,φ)*measuredGraphR g (t,φ))=
    fun t=>radialWeight t*weakPointwiseCosMoment (weakUnweightedR u) n α t*deriv η t:=by
    funext t;unfold weakPointwiseCosMoment
    conv_rhs => rw [mul_assoc,←integral_mul_const,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun φ=>by
      change radialWeight t*weakUnweightedR u (t,φ)*graphRadial (compactPhaseTrial n α η) t φ=_
      rw [compact_phase_radial E];unfold phaseModeR;ring
  have E1:(fun t=>∫φ in Ioc (0:ℝ) (2*π),physicalCubicRadialCurrent h t φ*measuredGraphR g (t,φ))=
    fun t=>cubicSourceRadialCosMoment h n α t*deriv η t:=by
    funext t;unfold cubicSourceRadialCosMoment weakPointwiseCosMoment
    rw [←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun φ=>by
      change physicalCubicRadialCurrent h t φ*graphRadial (compactPhaseTrial n α η) t φ=_
      rw [compact_phase_radial E];unfold phaseModeR;ring
  have E2:(fun t=>∫φ in Ioc (0:ℝ) (2*π),angularWeight t*η t*z (t,φ)*cos ((n:ℝ)*φ+α))=
    fun t=>angularWeight t*weakPointwiseCosMoment z n α t*η t:=by
    funext t;unfold weakPointwiseCosMoment
    conv_rhs => rw [mul_assoc,←integral_mul_const,←integral_const_mul]
    apply integral_congr_ae;exact ae_of_all _ fun φ=>by ring
  rw [E0,E1,E2] at L0
  -- The angular source moment vanishes in the zero channel,
  -- without dividing by its frequency.
  by_cases Z:n=0
  · subst n;norm_num at L0 ⊢
    exact L0
  · have N:(n:ℝ)≠0:=by exact_mod_cast Z
    have AJ:Integrable (fun x=>physicalCubicAngularCurrent h x.1 x.2*η x.1*sin ((n:ℝ)*x.2+α)) diskMeasure:=by
      apply (JA.const_mul (-1/(n:ℝ))).congr
      exact ae_of_all _ fun x=>by
        change (-1/(n:ℝ))*(physicalCubicAngularCurrent h x.1 x.2*graphAngular (compactPhaseTrial n α η) x.1 x.2)=
          physicalCubicAngularCurrent h x.1 x.2*η x.1*sin ((n:ℝ)*x.2+α)
        rw [compact_phase_angular];unfold phaseModeA;field_simp [N] <;> ring
    have AJ0:Integrable sa (μ.prod ν):=AJ
    rw [integral_prod _ AJ0] at L0
    have E3:(fun t=>∫φ in Ioc (0:ℝ) (2*π),physicalCubicAngularCurrent h t φ*η t*sin ((n:ℝ)*φ+α))=
      fun t=>cubicSourceAngularSinMoment h n α t*η t:=by
      funext t;unfold cubicSourceAngularSinMoment weakPointwiseSinMoment
      rw [←integral_mul_const]
      apply integral_congr_ae;exact ae_of_all _ fun φ=>by ring
    have E4:(fun t=>∫φ in Ioc (0:ℝ) (2*π),sa (t,φ))=fun t=>cubicSourceAngularSinMoment h n α t*η t:=E3
    rw [E4] at L0
    linarith only [L0]

#print axioms actual_weak_modal_first_order_jacobi
end AdS4CFT3.DiskQES.Angular
