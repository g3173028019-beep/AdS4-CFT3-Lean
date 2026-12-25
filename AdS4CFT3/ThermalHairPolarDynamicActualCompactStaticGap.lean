import AdS4CFT3.ThermalHairPolarDynamicActualStaticGap

/-!
# Uniform positive-growth gap for the actual compact physical family

With true analytic static extensions at each harmonic,
the complete set of positive growth frequencies is
finite and every frequency is real. It follows that a
single positive neighborhood of the static threshold
contains no homogeneous growing mode of any compact
positive angular harmonic. This is a gap for growth
frequencies at fixed background and Robin coupling,
not a decay gap for the imaginary-frequency spectrum.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem actual_compact_Robin_uniform_static_gap {ι:Type*}
    (K:CompactHarmonicSpectrum ι)
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    (C:∀i,WeylBackground (P.withHarmonic (K.eigenvalue i)))
    (A:∀i,AnalyticIncomingSource (P.withHarmonic (K.eigenvalue i)))
    {κ a h₀:ℝ} (ra:P.R<a) (cut:∀r≥a,0<robinEll P.mu κ r)
    (dp:∀r>P.R,0<P.d r)
    (strong:Tendsto (fun r=>Angular.Tip.forceRatio (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r))
      (𝓝[>]P.R) (𝓝 h₀))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (staticExtension:∀i,∃e:ℂ→ℂ,AnalyticAt ℂ e 0∧
      ∀ᶠ z:ℂ in 𝓝 0,0<z.re→(A i).robinDet κ z=e z):
    ∃ε:ℝ,0<ε∧∀(i:ι)(z:ℂ),0<z.re→‖z‖<ε→
      ¬RealRobinMode (P.withHarmonic (K.eigenvalue i)) κ z:=
  finite_positive_real_labels_gap (G:=fun i z=>RealRobinMode (P.withHarmonic (K.eigenvalue i)) κ z)
    (fun i z hz W=>(C i).robin_growth_is_real hz W)
    (actual_compact_all_Robin_growth_spectrum_finite K B C A ra cut dp strong bgQ staticExtension)

#print axioms actual_compact_Robin_uniform_static_gap
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
