import AdS4CFT3.ThermalHairPolarDynamicActualCompactPhysicalFiniteSpectrum
import AdS4CFT3.ThermalHairPolarDynamicActualTipForceRegularity

/-!
# Concrete finite-hair growing spectra without an assumed incoming family

The numerical spectral set is the set of genuine physical on-shell,
incoming, normalizable gravitational and BF scalar boundary solutions.
It is finite on the complex growing half-plane: the positive energy
identity excludes nonreal growth and the actual analytic canonical
source pencil has finitely many positive real zeros. Its actual
normalized physical columns have now been constructed for every
positive-real-part frequency from the true nonextremal background,
so no independent assumption of their analytic existence remains.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window Frequency UVScale
open scoped Topology

theorem actual_smooth_horizon_force_limit {P:PhysicalWeylProblem}
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (B:WeylBackground P):
    Tendsto (fun r=>Angular.Tip.forceRatio
      (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r))
      (𝓝[>]P.R) (𝓝 (P.g*P.R^4*p₀^3-2*P.R^2*p₀-P.R^3*p₁)):=by
  have J(r:ℝ)(hr:P.R<r):DifferentiableAt ℝ P.p r:=by
    have jp:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.gradient r hr)
    have K:HasDerivAt P.p
      ((scalarGradientJet r (realLift P.d r) (realLift P.s r) (realLift P.Z r)
        (realLift P.p r) (realLift P.b r) P.g).re) r:=by
      simpa [realLift,Function.comp_def] using jp
    exact K.differentiableAt
  exact Angular.actual_smooth_gradient_force_ratio_limit (l:=P.lam)
    B.geom T.radius (fun r hr=>(T.speed r hr).ne')
    (fun r hr=>(J r hr).hasDerivAt) T.scalarTip T.scalarNormal

theorem actual_concrete_complete_growth_spectra
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p) (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ l r 4)) atTop (𝓝 0)):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    {z:ℂ|0<z.re∧¬DirichletFree P z}.Finite ∧
    {z:ℂ|0<z.re∧RealRobinMode P κ z}.Finite:=by
  let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
  let A:=actual_global_analytic_physical_family T B clock field F
  obtain ⟨D,G⟩:=actual_physical_complete_positive_growth_spectra_finite T B A clock field F κ bgQ
  refine ⟨(D.image Complex.ofReal).subset ?_,(G.image Complex.ofReal).subset ?_⟩
  · rintro z ⟨zp,W⟩
    have zi:z.im=0:=by
      by_contra h
      exact W (B.dirichlet_free_offaxis zp h)
    have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
    refine ⟨z.re,⟨zp,?_⟩,eq⟩
    have h:¬DirichletFree P (z.re:ℂ):=by rwa [eq]
    have rp:0<(z.re:ℂ).re:=zp
    exact not_ne_iff.mp (fun ne=>h ((A.dirichlet_free_iff B rp).mpr ne))
  · rintro z ⟨zp,W⟩
    have zi:=B.robin_growth_is_real zp W
    have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
    refine ⟨z.re,⟨zp,?_⟩,eq⟩
    rwa [eq]

set_option maxHeartbeats 800000 in
/-- Compact positive scalar modes of one geometrical branch. This first
form keeps the variation of the geometric nondegeneracy certificate
explicit, while constructing every incoming source family. -/
theorem actual_concrete_compact_growth_finite
    {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (C:∀i,WeylBackground
      ⟨R,γ,K.eigenvalue i,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p) (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ l r 4)) atTop (𝓝 0)):
    {q : ι × ℂ | 0<q.2.re∧RealRobinMode
      ⟨R,γ,K.eigenvalue q.1,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩ κ q.2}.Finite:=by
  let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
  have force:=actual_smooth_horizon_force_limit (P:=P) T B
  let A(i:ι):AnalyticIncomingSource (P.withHarmonic (K.eigenvalue i)):=
    actual_global_analytic_physical_family T (C i) clock field F
  exact actual_compact_complete_physical_growth_finite K T B C A clock field F κ force bgQ

#print axioms actual_smooth_horizon_force_limit
#print axioms actual_concrete_complete_growth_spectra
#print axioms actual_concrete_compact_growth_finite
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
