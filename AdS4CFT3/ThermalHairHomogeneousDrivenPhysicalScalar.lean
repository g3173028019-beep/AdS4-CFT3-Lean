import AdS4CFT3.ThermalHairHomogeneousActualSpectralResponse

/-!
# Arbitrary driven homogeneous physical scalar and actual BF scheme change

The retarded scalar readout is not just a ratio of two named
functions. Whenever the corresponding true source is nonzero,
rescale the actual normalized regular advanced wave to realize
an arbitrary complex Dirichlet or mixed source. The optical
master rows, actual advanced normalization and strong BF traces
all scale together. The actual BP scheme transformation follows
from the logarithm shift, so kappa must shift with the finite
value exactly once. This preserves the driven Robin response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def scaleHomogeneousWave (a:ℂ) (f:ℝ→ℂ) (r:ℝ):ℂ:=a*f r

theorem actual_homogeneous_scale_optical_wave {R:ℝ} {γ z:ℂ}
    {d s p M ψ η:ℝ→ℂ}
    (H:OpticalMasterRows R γ z d s p M ψ η) (a:ℂ):
    OpticalMasterRows R γ z d s p M (scaleHomogeneousWave a ψ) (scaleHomogeneousWave a η):=by
  constructor
  · intro r hr
    apply ((H.field r hr).const_mul a).congr_deriv
    unfold scaleHomogeneousWave
    ring
  · intro r hr
    apply ((H.normal r hr).const_mul a).congr_deriv
    unfold scaleHomogeneousWave
    ring

theorem actual_homogeneous_scale_advanced_wave
    {R:ℝ} {s τ:ℝ→ℝ} {z:ℂ} {ψ η b c:ℝ→ℂ} {bH cH:ℂ}
    (A:HomogeneousAdvancedTrace R s τ z ψ η b c bH cH) (a:ℂ):
    HomogeneousAdvancedTrace R s τ z (scaleHomogeneousWave a ψ) (scaleHomogeneousWave a η)
      (scaleHomogeneousWave a b) (scaleHomogeneousWave a c) (a*bH) (a*cH):=by
  refine ⟨A.size.const_mul a,A.gradient.const_mul a,?_,?_⟩
  · filter_upwards [A.field] with r h
    unfold scaleHomogeneousWave
    rw [h]
    ring
  · filter_upwards [A.normal] with r h
    unfold scaleHomogeneousWave
    rw [h]
    ring

theorem actual_homogeneous_scale_BF_trace
    {μ:ℝ} {s:ℝ→ℝ} {ψ η:ℝ→ℂ} {α β:ℂ}
    (A:HomogeneousBFTrace μ s ψ η α β) (a:ℂ):
    HomogeneousBFTrace μ s (scaleHomogeneousWave a ψ) (scaleHomogeneousWave a η) (a*α) (a*β):=by
  constructor
  · apply (A.response.const_mul a).congr'
    filter_upwards with r
    unfold homogeneousBFValue scaleHomogeneousWave
    ring
  · apply (show Tendsto (fun r=>a*(dynBFLog μ r*(homogeneousBFNormal s ψ η r-α))) atTop (𝓝 0)
      by simpa only [mul_zero] using A.normal.const_mul a).congr'
    filter_upwards with r
    unfold homogeneousBFNormal homogeneousBFValue scaleHomogeneousWave
    ring

theorem actual_homogeneous_dirichlet_driven_wave
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (F:ActualHomogeneousResponseFamily P τ)
    {z:ℂ} (zp:z∈closedLaplace) (nonzero:F.α z≠0) (j:ℂ):
    ∃(ψ η b c:ℝ→ℂ)(bH cH:ℂ),
      OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) ψ η∧
      HomogeneousAdvancedTrace P.R P.s τ z ψ η b c bH cH∧
      HomogeneousBFTrace P.mu P.s ψ η j (j*actualDirichletResponse F.α F.β z):=by
  let a:=j/F.α z
  obtain ⟨H,A,B⟩:=F.physical z zp
  have α:a*F.α z=j:=div_mul_cancel₀ _ nonzero
  have β:a*F.β z=j*actualDirichletResponse F.α F.β z:=by
    unfold a actualDirichletResponse
    ring
  refine ⟨scaleHomogeneousWave a (F.ψ z),scaleHomogeneousWave a (F.η z),
    scaleHomogeneousWave a (F.b z),scaleHomogeneousWave a (F.c z),
    a*(P.R:ℂ),a*F.cH z,actual_homogeneous_scale_optical_wave H a,
    actual_homogeneous_scale_advanced_wave A a,?_⟩
  simpa only [α,β] using actual_homogeneous_scale_BF_trace B a

theorem actual_homogeneous_robin_driven_wave
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (F:ActualHomogeneousResponseFamily P τ)
    {z:ℂ} (zp:z∈closedLaplace) (κ:ℝ) (nonzero:actualRobinSource κ F.α F.β z≠0) (j:ℂ):
    ∃(ψ η b c:ℝ→ℂ)(bH cH β:ℂ),
      OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) ψ η∧
      HomogeneousAdvancedTrace P.R P.s τ z ψ η b c bH cH∧
      HomogeneousBFTrace P.mu P.s ψ η (j*actualRobinResponse κ F.α F.β z) β∧
      (κ:ℂ)*(j*actualRobinResponse κ F.α F.β z)-β=j:=by
  let a:=j/actualRobinSource κ F.α F.β z
  obtain ⟨H,A,B⟩:=F.physical z zp
  have α:a*F.α z=j*actualRobinResponse κ F.α F.β z:=by
    unfold a actualRobinResponse
    ring
  refine ⟨scaleHomogeneousWave a (F.ψ z),scaleHomogeneousWave a (F.η z),
    scaleHomogeneousWave a (F.b z),scaleHomogeneousWave a (F.c z),
    a*(P.R:ℂ),a*F.cH z,a*F.β z,actual_homogeneous_scale_optical_wave H a,
    actual_homogeneous_scale_advanced_wave A a,?_,?_⟩
  · simpa only [α] using actual_homogeneous_scale_BF_trace B a
  · rw [←α]
    have eq:(κ:ℂ)*(a*F.α z)-a*F.β z=a*actualRobinSource κ F.α F.β z:=by
      unfold actualRobinSource
      ring
    rw [eq]
    exact div_mul_cancel₀ _ nonzero

theorem actual_homogeneous_nonzero_axis_driven_BF
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (F:ActualHomogeneousResponseFamily P τ)
    {z:ℂ} (iz:z.re=0) (zi:z.im≠0) (κ:ℝ) (j:ℂ):
    (∃(ψ η b c:ℝ→ℂ)(bH cH:ℂ),
      OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) ψ η∧
      HomogeneousAdvancedTrace P.R P.s τ z ψ η b c bH cH∧
      HomogeneousBFTrace P.mu P.s ψ η j (j*actualDirichletResponse F.α F.β z))∧
    (∃(ψ η b c:ℝ→ℂ)(bH cH β:ℂ),
      OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) ψ η∧
      HomogeneousAdvancedTrace P.R P.s τ z ψ η b c bH cH∧
      HomogeneousBFTrace P.mu P.s ψ η (j*actualRobinResponse κ F.α F.β z) β∧
      (κ:ℂ)*(j*actualRobinResponse κ F.α F.β z)-β=j):=by
  have zp:z∈closedLaplace:=by change 0≤z.re;rw [iz]
  obtain ⟨a,b⟩:=F.no_nonreal_growth z zp zi
  exact ⟨actual_homogeneous_dirichlet_driven_wave F zp a j,actual_homogeneous_robin_driven_wave F zp κ (b κ) j⟩

#print axioms actual_homogeneous_dirichlet_driven_wave
#print axioms actual_homogeneous_robin_driven_wave
#print axioms actual_homogeneous_nonzero_axis_driven_BF
end AdS4CFT3.Scalar.Thermal.Homogeneous
