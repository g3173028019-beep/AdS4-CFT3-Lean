import AdS4CFT3.ThermalHairPolarDynamicPhysicalAngularFamily
import AdS4CFT3.ThermalHairPolarDynamicHarmonicGrowthCounting
import AdS4CFT3.ThermalHairPolarDynamicWeylSpectralBounds

/-!
# Compact-horizon actual low-angle support and uniform growth cutoff

The harmonic finite-sublevel property is the standard
compact Laplace spectral theorem input, stated separately
from the actual Einstein–KG geometry. No global low-mode
sign assumption is used. The angular threshold, complex
reality and squared growth bound come from the physical
OnShell equations of the same fixed finite-hair background.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem actual_compact_low_angular_growth_support {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    (C:∀i,WeylBackground (P.withHarmonic (K.eigenvalue i)))
    {κ a h₀:ℝ} (ra:P.R<a) (cut:∀r≥a,0<robinEll P.mu κ r)
    (dp:∀r>P.R,0<P.d r)
    (strong:Tendsto (fun r=>Angular.Tip.forceRatio (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r))
      (𝓝[>]P.R) (𝓝 h₀))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    {i:ι|∃z:ℂ,0<z.re∧RealRobinMode (P.withHarmonic (K.eigenvalue i)) κ z}.Finite:=by
  obtain ⟨L,L0,H⟩:=actual_high_angular_real_Robin_entire_halfplane B ra cut dp strong bgQ
  exact compact_low_angle_support K (L:=L) (fun i hi z hz=>H _ hi (C i) z hz)

theorem actual_compact_real_Robin_growth_uniform_bound {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    (C:∀i,WeylBackground (P.withHarmonic (K.eigenvalue i)))
    {κ a h₀:ℝ} (ra:P.R<a) (cut:∀r≥a,0<robinEll P.mu κ r)
    (dp:∀r>P.R,0<P.d r)
    (strong:Tendsto (fun r=>Angular.Tip.forceRatio (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r))
      (𝓝[>]P.R) (𝓝 h₀))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    ∃Q:ℝ,0≤Q∧∀(i:ι) (z:ℂ),0<z.re→Q<z.re^2→¬RealRobinMode (P.withHarmonic (K.eigenvalue i)) κ z:=by
  obtain ⟨L,L0,H⟩:=actual_high_angular_real_Robin_entire_halfplane B ra cut dp strong bgQ
  have each(i:ι):∃Q:ℝ,0≤Q∧∀r:ℝ,0<r→Q<r^2→¬RealRobinMode (P.withHarmonic (K.eigenvalue i)) κ (r:ℂ):=
    (C i).robin_real_growth_cutoff κ bgQ
  obtain ⟨Q,Q0,U⟩:=compact_growth_uniform_cutoff K
    (G:=fun i r=>RealRobinMode (P.withHarmonic (K.eigenvalue i)) κ (r:ℂ)) (L:=L)
    (fun i hi r rp=>H _ hi (C i) (r:ℂ) rp) each
  refine ⟨Q,Q0,?_⟩
  intro i z zr cut W
  have zi: z.im=0:=(C i).robin_growth_is_real zr W
  have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
  rw [←eq] at W
  exact U i z.re zr cut W

#print axioms actual_compact_low_angular_growth_support
#print axioms actual_compact_real_Robin_growth_uniform_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
