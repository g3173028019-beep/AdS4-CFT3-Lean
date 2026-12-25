import AdS4CFT3.ThermalHairPolarDynamicLocalClosedPhysicalDrive
import AdS4CFT3.ThermalHairPolarDynamicLocalCanonicalStaticPencil

/-!
# Actual retarded boundary responses extend unambiguously to nonzero real frequency

A local regular advanced analytic pair through a nonzero imaginary
Laplace frequency has a nonsingular Dirichlet and any fixed-real-Robin
source determinant by the original physical absorption theorem. Its
Cramer outputs are consequently analytic on a neighborhood of that
frequency. On the interior growing half-plane their true physical
incoming fields coincide with the previously constructed globally
analytic incoming response fields (physical boundary uniqueness).
On the axis itself its source-driven field is the genuine regular
advanced TracedMode with that actual source and complete readouts.

The continuation is a local holomorphic extension of the physical
response from Re z>0, not an assertion of canonical decay on the axis
or of nonvanishing static determinants at z=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Frequency
open scoped Topology
namespace LocalFullRegularAdvancedFamily
variable {P:PhysicalWeylProblem} {τ:ℝ→ℝ} {z₀:ℂ} (L:LocalFullRegularAdvancedFamily P τ z₀)

theorem actual_dirichlet_axis_response_agreement (B:WeylBackground P)
    (A:FullAnalyticIncomingSource P) (T:ReducedPhysicalTip P)
    (phaseDecay:∀z:ℂ,0<z.re→Tendsto (fun r=>Complex.exp (z*(τ r:ℂ))) (𝓝[>]P.R) (𝓝 0))
    (iz:z₀.re=0) (zn:z₀≠0) (D:L.localSourceDet L.α z₀≠0)
    (m α:ℂ):
    ∀ᶠ z in 𝓝 z₀,0<z.re→
      A.drivenScalar m α z=L.localDriven L.α L.β m α z∧
      A.drivenShear m α z=L.localDriven L.α L.h m α z∧
      A.drivenCurrent m α z=L.localDriven L.α L.j m α z:=by
  have i0:z₀.im≠0:=by
    intro i
    exact zn (by apply Complex.ext <;> simp [iz,i])
  have im:∀ᶠ z:ℂ in 𝓝 z₀,z.im≠0:=Complex.continuous_im.continuousAt.eventually_ne i0
  filter_upwards [L.physical,L.local_source_nonzero_near L.α L.αAnalytic D,im] with z E d zi zp
  have nz:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  obtain ⟨K,hm,ha,hb,hh,hj⟩:=E zp.le nz
  obtain ⟨w,W,WM⟩:=L.actual_local_growing_driven_wave B T zp (phaseDecay z zp)
    L.α m α d K hm ha hb hh hj
  rw [(L.local_drive_exact_sources L.α m α d).2] at W
  have gd:=A.toAnalyticIncomingSource.dirichlet_nonzero_offaxis B zp zi
  obtain ⟨v,V,VM⟩:=A.actual_driven_full_trace m α zp gd
  exact (A.actual_driven_full_trace_unique B zp gd V VM W WM).2

theorem actual_robin_axis_response_agreement (B:WeylBackground P)
    (A:FullAnalyticIncomingSource P) (T:ReducedPhysicalTip P)
    (phaseDecay:∀z:ℂ,0<z.re→Tendsto (fun r=>Complex.exp (z*(τ r:ℂ))) (𝓝[>]P.R) (𝓝 0))
    (iz:z₀.re=0) (zn:z₀≠0) (κ:ℝ) (D:L.localSourceDet (L.localRobinRow κ) z₀≠0)
    (m j:ℂ):
    ∀ᶠ z in 𝓝 z₀,0<z.re→
      A.robinScalar κ m j z=L.localDriven (L.localRobinRow κ) L.α m j z∧
      A.robinValue κ m j z=L.localDriven (L.localRobinRow κ) L.β m j z∧
      A.robinShear κ m j z=L.localDriven (L.localRobinRow κ) L.h m j z∧
      A.robinCurrent κ m j z=L.localDriven (L.localRobinRow κ) L.j m j z:=by
  have i0:z₀.im≠0:=by
    intro i
    exact zn (by apply Complex.ext <;> simp [iz,i])
  have im:∀ᶠ z:ℂ in 𝓝 z₀,z.im≠0:=Complex.continuous_im.continuousAt.eventually_ne i0
  let row:=L.localRobinRow κ
  have ro:=L.local_source_nonzero_near row (L.local_robin_row_analytic κ) D
  filter_upwards [L.physical,ro,im] with z E d zi zp
  have nz:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  obtain ⟨K,hm,ha,hb,hh,hj⟩:=E zp.le nz
  obtain ⟨w,W,WM⟩:=L.actual_local_growing_driven_wave B T zp (phaseDecay z zp) row m j d K hm ha hb hh hj
  have J:=(L.local_robin_drive_exact κ m j d).2
  have gd:=A.toAnalyticIncomingSource.robin_nonzero_offaxis B zp zi κ
  obtain ⟨v,V,VM,JV⟩:=A.actual_Robin_driven_full_trace κ m j zp gd
  have stable:¬RealRobinMode P κ z:=fun W=>zi (B.robin_growth_is_real zp W)
  exact (FullAnalyticIncomingSource.actual_Robin_full_trace_unique B zp stable V VM W WM JV J).2

end LocalFullRegularAdvancedFamily
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window Frequency UVScale
open scoped Topology

/-- A genuine local analytic continuation of all canonical Dirichlet
and mixed bulk boundary-response channels at each nonzero real frequency,
with the original regular incoming field realizing their boundary value. -/
theorem actual_finite_hair_nonzero_real_frequency_continuation
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p)
    {z₀:ℂ} (iz:z₀.re=0) (zn:z₀≠0):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    let A:=actual_global_analytic_full_physical_family T B clock field F
    ∃L:LocalFullRegularAdvancedFamily P τ z₀,
      L.localSourceDet L.α z₀≠0 ∧
      (∀κ:ℝ,L.localSourceDet (L.localRobinRow κ) z₀≠0) ∧
      (∀m α:ℂ,
        AnalyticAt ℂ (L.localDriven L.α L.β m α) z₀ ∧
        AnalyticAt ℂ (L.localDriven L.α L.h m α) z₀ ∧
        AnalyticAt ℂ (L.localDriven L.α L.j m α) z₀ ∧
        (∀ᶠ z in 𝓝 z₀,0<z.re→A.drivenScalar m α z=L.localDriven L.α L.β m α z∧
          A.drivenShear m α z=L.localDriven L.α L.h m α z∧
          A.drivenCurrent m α z=L.localDriven L.α L.j m α z) ∧
        (∃(w:ℝ→Cell)(a:ℝ→Advanced)(t:Advanced),
          TracedMode R γ l d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
            (fun r=>Real.log (r/μ)) (fun r=>r*Real.sqrt r) (fun r=>Complex.exp (z₀*(τ r:ℂ))) z₀ m
            (L.localDriven L.α L.h m α z₀) (L.localDriven L.α L.j m α z₀)
            α (L.localDriven L.α L.β m α z₀) w a t)) ∧
      (∀(κ:ℝ)(m j:ℂ),
        let row:=L.localRobinRow κ
        AnalyticAt ℂ (L.localDriven row L.α m j) z₀ ∧
        AnalyticAt ℂ (L.localDriven row L.β m j) z₀ ∧
        AnalyticAt ℂ (L.localDriven row L.h m j) z₀ ∧
        AnalyticAt ℂ (L.localDriven row L.j m j) z₀ ∧
        (∀ᶠ z in 𝓝 z₀,0<z.re→A.robinScalar κ m j z=L.localDriven row L.α m j z∧
          A.robinValue κ m j z=L.localDriven row L.β m j z∧
          A.robinShear κ m j z=L.localDriven row L.h m j z∧
          A.robinCurrent κ m j z=L.localDriven row L.j m j z) ∧
        (∃(w:ℝ→Cell)(a:ℝ→Advanced)(t:Advanced),
          TracedMode R γ l d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
            (fun r=>Real.log (r/μ)) (fun r=>r*Real.sqrt r) (fun r=>Complex.exp (z₀*(τ r:ℂ))) z₀ m
            (L.localDriven row L.h m j z₀) (L.localDriven row L.j m j z₀)
            (L.localDriven row L.α m j z₀) (L.localDriven row L.β m j z₀) w a t∧
          (κ:ℂ)*L.localDriven row L.α m j z₀-L.localDriven row L.β m j z₀=j)):=by
  let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
  let A:=actual_global_analytic_full_physical_family T B clock field F
  obtain ⟨L⟩:=actual_local_regular_full_frequency_family T B clock field F (le_of_eq iz.symm)
  obtain ⟨D0,R0⟩:=L.actual_axis_source_det_nonzero T B iz zn
  obtain ⟨sl,zl⟩:=actual_horizon_real_speed_redshift_limits T B.geom
  let tip:=ReducedPhysicalTip.fromNonextremalRealLimits B T.lapseTipPos T.gravity
    T.lapseTip sl zl T.scalarTip T.potentialTip
  have hclock:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio clock
  have decay(z:ℂ)(zp:0<z.re):Tendsto (fun r=>Complex.exp (z*(τ r:ℂ))) (𝓝[>]R) (𝓝 0):=
    actual_optical_factor_zero hclock zp
  refine ⟨L,D0,R0,?_,?_⟩
  · intro m α
    obtain ⟨w,a,t,_,_,W⟩:=L.actual_axis_dirichlet_wave B T iz zn m α
    exact ⟨L.local_driven_analytic L.α L.β L.αAnalytic L.βAnalytic D0 m α,
      L.local_driven_analytic L.α L.h L.αAnalytic L.hAnalytic D0 m α,
      L.local_driven_analytic L.α L.j L.αAnalytic L.jAnalytic D0 m α,
      L.actual_dirichlet_axis_response_agreement B A tip decay iz zn D0 m α,⟨w,a,t,W⟩⟩
  · intro κ m j
    let row:=L.localRobinRow κ
    have R:=L.local_robin_row_analytic κ
    obtain ⟨w,a,t,_,_,W,J⟩:=L.actual_axis_robin_wave B T iz zn κ m j
    exact ⟨L.local_driven_analytic row L.α R L.αAnalytic (R0 κ) m j,
      L.local_driven_analytic row L.β R L.βAnalytic (R0 κ) m j,
      L.local_driven_analytic row L.h R L.hAnalytic (R0 κ) m j,
      L.local_driven_analytic row L.j R L.jAnalytic (R0 κ) m j,
      L.actual_robin_axis_response_agreement B A tip decay iz zn κ (R0 κ) m j,⟨w,a,t,W,J⟩⟩

#print axioms LocalFullRegularAdvancedFamily.actual_dirichlet_axis_response_agreement
#print axioms LocalFullRegularAdvancedFamily.actual_robin_axis_response_agreement
#print axioms actual_finite_hair_nonzero_real_frequency_continuation
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
