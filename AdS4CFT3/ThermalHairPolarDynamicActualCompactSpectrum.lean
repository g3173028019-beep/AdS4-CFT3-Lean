import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource
import AdS4CFT3.ThermalHairPolarDynamicPhysicalCompactCounting

/-!
# Actual compact-horizon finite growing spectrum away from static threshold

For every positive compact angular harmonic, the physical
two-column analytic incoming basis and genuine strong BF
traces are used as the source-family input. The actual
uniform angular stability threshold and complex-frequency
reality are already theorems; analytic determinant
isolation and finite growth cutoff yield finiteness of
the whole growing harmonic-frequency set for Re z≥ε>0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem actual_compact_Robin_growth_spectrum_finite_away_zero {ι:Type*}
    (K:CompactHarmonicSpectrum ι)
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    (C:∀i,WeylBackground (P.withHarmonic (K.eigenvalue i)))
    (A:∀i,AnalyticIncomingSource (P.withHarmonic (K.eigenvalue i)))
    {κ a h₀ ε:ℝ} (ra:P.R<a) (cut:∀r≥a,0<robinEll P.mu κ r)
    (dp:∀r>P.R,0<P.d r)
    (strong:Tendsto (fun r=>Angular.Tip.forceRatio (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r))
      (𝓝[>]P.R) (𝓝 h₀))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (ep:0<ε):
    {p : ι × ℂ | ε≤p.2.re∧RealRobinMode (P.withHarmonic (K.eigenvalue p.1)) κ p.2}.Finite:=by
  obtain ⟨L,L0,H⟩:=actual_high_angular_real_Robin_entire_halfplane B ra cut dp strong bgQ
  refine compact_growth_full_halfplane_finite K (G:=fun i z=>RealRobinMode (P.withHarmonic (K.eigenvalue i)) κ z) (L:=L) ep ?_ ?_ ?_
  · intro i hi z hz;exact H _ hi (C i) z hz
  · intro i z hz W;exact (C i).robin_growth_is_real hz W
  · intro i;exact (A i).real_robin_modes_finite (C i) κ ep bgQ

#print axioms actual_compact_Robin_growth_spectrum_finite_away_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
