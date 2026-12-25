import AdS4CFT3.DiskQESAngularInfiniteCubicModeCurrentJets
import AdS4CFT3.DiskQESAngularWeakModalPhysicalODE
import AdS4CFT3.DiskQESAngularWeakModalLocalIntegrability
import AdS4CFT3.DiskQESLocalScalarWeakJacobiRegularity

/-!
# Genuine local C² radial representatives of every weak cubic Fourier mode

The full periodic cubic correction already has actual
weak physical height and gradient. Its scalar moments
are locally integrable, obey the actual modal tested
first-order equations, and have true continuous source
current coefficients. Applying the checked scalar weak
primitive and classical local Jacobi lift gives an actual
locally C² radial representative for every integer
frequency and phase. This is a modewise strong interior
regularity theorem; summability of all corrected
classical jets and full pointwise boundary regularity
remain separate tasks.
-/
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped Topology Interval InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_infinite_cubic_mode_local_strong {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (q : ℕ) (β : ℝ) {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    let h:=infiniteClosedGraph n α j
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
    ∃v:ℝ→ℝ,ContinuousOn v (Icc r s) ∧
      (∀ᵐt ∂volume.restrict (Ioo r s),v t=weakPointwiseCosMoment z q β t) ∧
      (∀ᵐt ∂volume.restrict (Ioo r s),deriv v t=weakPointwiseCosMoment (weakUnweightedR u) q β t) ∧
      (∀t∈Ioo r s,DifferentiableAt ℝ v t ∧ DifferentiableAt ℝ (deriv v) t ∧
        HasDerivAt (fun x=>radialWeight x*deriv v x)
          ((q:ℝ)^2*angularWeight t*v t+(q:ℝ)*cubicSourceAngularSinMoment h q β t+
            (∫φ in Ioc (0:ℝ) (2*π),infiniteCubicSourceR n α j t φ*cos ((q:ℝ)*φ+β))) t) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  have U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
  let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
  let f:=weakPointwiseCosMoment z q β
  let g:=weakPointwiseCosMoment (weakUnweightedR u) q β
  let A:=cubicSourceRadialCosMoment h q β
  let B1:=cubicSourceAngularSinMoment h q β
  let AD:=fun t=>∫φ in Ioc (0:ℝ) (2*π),infiniteCubicSourceR n α j t φ*cos ((q:ℝ)*φ+β)
  have FI:IntervalIntegrable f volume r s:=compact_cos_moment_interval_integrable RS.le
    ((Lp.memLp z).mono_measure (compact_green_measure_le R S)) q β
  have GI:IntervalIntegrable g volume r s:=compact_cos_moment_interval_integrable RS.le
    (weak_unweighted_radial_local_memLp u R RS S) q β
  have Z:∀t∈Icc r s,t∈Ioo (0:ℝ) 1:=fun t T=>⟨R.trans_le T.1,T.2.trans_lt S⟩
  have AC:ContinuousOn A (Icc r s):=fun t T=>(actual_infinite_cubic_radial_cos_moment_derivative H.smooth α q β (Z t T)).continuousAt.continuousWithinAt
  have BC:ContinuousOn B1 (Icc r s):=infinite_cubic_angular_sine_moment_continuous_strip H.smooth α q β R RS.le
    (d:=(s+1)/2) (by linarith only [S]) (by linarith only [S])
  have PC:ContinuousOn radialWeight (Icc r s):=fun t T=>(jacobi_radial_weight_d (Z t T)).continuousAt.continuousWithinAt
  have WC:ContinuousOn angularWeight (Icc r s):=fun t T=>(jacobi_angular_weight_d (Z t T)).continuousAt.continuousWithinAt
  have W0:ScalarWeakDerivativeOn r s f g:=by
    refine ⟨FI,GI,?_⟩
    intro η E K T
    let r₀:=r/2
    let s₀:=(s+1)/2
    have R0:0<r₀:=by dsimp [r₀];linarith only [R]
    have S0:s₀<1:=by dsimp [s₀];linarith only [S]
    have A0:r₀<r:=by dsimp [r₀];linarith only [R]
    have B0:s<s₀:=by dsimp [s₀];linarith only [S]
    have K0:∀t∉Icc r s,η t=0:=fun t X=>notMem_support.mp (fun Y=>X (Ioo_subset_Icc_self (T (subset_closure Y))))
    have L:=actual_height_radial_moment_test H0 (periodic_gradient_closure_le H0 P U) E R0 (A0.trans (RS.trans B0))
      S0 A0 B0 K0 q β
    have C:(∫t in Ioo (0:ℝ) 1,f t*deriv η t+g t*η t)=(∫t in r..s,f t*deriv η t+g t*η t):=
      compact_supported_scalar_full_chart_eq_interval R RS S (fun t X=>by
        obtain ⟨E0,E1⟩:=compact_test_derivative_outside_tsupport T X
        rw [E0,E1,mul_zero,mul_zero,add_zero])
    have E0:Continuous (deriv η):=(E.deriv' (n:=1)).continuous
    rw [←intervalIntegral.integral_add (FI.mul_continuousOn E0.continuousOn) (GI.mul_continuousOn E.continuous.continuousOn),←C]
    exact L
  have W1:ScalarWeakDerivativeOn r s (fun t=>radialWeight t*g t-A t)
      (fun t=>(q:ℝ)^2*angularWeight t*f t+(q:ℝ)*B1 t):=by
    have G0:IntervalIntegrable (fun t=>radialWeight t*g t) volume r s:=GI.continuousOn_mul (by rwa [uIcc_of_le RS.le])
    have F0:IntervalIntegrable (fun t=>angularWeight t*f t) volume r s:=FI.continuousOn_mul (by rwa [uIcc_of_le RS.le])
    have A1:IntervalIntegrable A volume r s:=AC.intervalIntegrable_of_Icc RS.le
    have B2:IntervalIntegrable B1 volume r s:=BC.intervalIntegrable_of_Icc RS.le
    have Cw:ContinuousOn (fun t=>(q:ℝ)^2*angularWeight t) (uIcc r s):=by
      rw [uIcc_of_le RS.le]
      exact continuousOn_const.mul WC
    have F1:IntervalIntegrable (fun t=>(q:ℝ)^2*angularWeight t*f t) volume r s:=FI.continuousOn_mul Cw
    refine ⟨G0.sub A1,F1.add (B2.const_mul (q:ℝ)),?_⟩
    intro η E K T
    have K0:∀t∉Icc r s,η t=0:=fun t X=>notMem_support.mp (fun Y=>X (Ioo_subset_Icc_self (T (subset_closure Y))))
    have L:=actual_weak_modal_first_order_jacobi H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X) E R S K0 q β
    have E0:Continuous (deriv η):=(E.deriv' (n:=1)).continuous
    have D0:ContinuousOn (deriv η) (uIcc r s):=E0.continuousOn
    have D1:ContinuousOn η (uIcc r s):=E.continuous.continuousOn
    have X0:=compact_supported_scalar_full_chart_eq_interval R RS S (f:=fun t=>radialWeight t*g t*deriv η t)
      (fun t X=>by rw [(compact_test_derivative_outside_tsupport T X).2,mul_zero])
    have X1:=compact_supported_scalar_full_chart_eq_interval R RS S (f:=fun t=>A t*deriv η t)
      (fun t X=>by rw [(compact_test_derivative_outside_tsupport T X).2,mul_zero])
    have X2:=compact_supported_scalar_full_chart_eq_interval R RS S (f:=fun t=>angularWeight t*f t*η t)
      (fun t X=>by rw [(compact_test_derivative_outside_tsupport T X).1,mul_zero])
    have X3:=compact_supported_scalar_full_chart_eq_interval R RS S (f:=fun t=>B1 t*η t)
      (fun t X=>by rw [(compact_test_derivative_outside_tsupport T X).1,mul_zero])
    change (∫t in Ioo (0:ℝ) 1,radialWeight t*g t*deriv η t)-
      (∫t in Ioo (0:ℝ) 1,A t*deriv η t)+(q:ℝ)^2*(∫t in Ioo (0:ℝ) 1,angularWeight t*f t*η t)+
      (q:ℝ)*(∫t in Ioo (0:ℝ) 1,B1 t*η t)=0 at L
    rw [X0,X1,X2,X3] at L
    simp_rw [sub_mul,add_mul]
    have Eq0:(fun t=>(q:ℝ)^2*angularWeight t*f t*η t)=fun t=>(q:ℝ)^2*(angularWeight t*f t*η t):=by funext t;ring
    have Eq1:(fun t=>(q:ℝ)*B1 t*η t)=fun t=>(q:ℝ)*(B1 t*η t):=by funext t;ring
    rw [intervalIntegral.integral_sub (G0.mul_continuousOn D0) (A1.mul_continuousOn D0),
      intervalIntegral.integral_add (F1.mul_continuousOn D1) ((B2.const_mul (q:ℝ)).mul_continuousOn D1),
      Eq0,Eq1,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    linarith only [L]
  exact actual_local_scalar_weak_jacobi_regular R RS S q f g A B1 AD AC BC
    (fun t T=>actual_infinite_cubic_radial_cos_moment_derivative H.smooth α q β (Z t (Ioo_subset_Icc_self T))) W0 W1

#print axioms actual_infinite_cubic_mode_local_strong
end AdS4CFT3.DiskQES.Angular
