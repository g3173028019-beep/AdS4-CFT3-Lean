import AdS4CFT3.ThermalHairPolarDynamicHighAngularFiniteStaticThreshold

/-!
# Actual critical Robin coupling tends to −∞ at large compact harmonics

The finite static Weyl threshold in high angular sectors
is uniquely determined by the physical one-sided limit,
independent of any choice of incoming normalization.
For every prescribed real Robin value κ₀ the true
high-angle potential estimate eventually excludes its
growing modes. Hence every actual static threshold is
eventually at most κ₀ as the compact harmonic eigenvalue
increases. In any true coherent family this proves the
critical coupling tends to −∞, without a uniform WKB
asymptotic expansion or planar approximation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem actual_high_angular_any_static_threshold_bound {P:PhysicalWeylProblem} (B:WeylBackground P)
    (dp:∀r>P.R,0<P.d r)
    {h:ℝ} (tip:Tendsto (fun r=>Angular.Tip.forceRatio
      (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r)) (𝓝[>]P.R) (𝓝 h))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (κ:ℝ):
    ∃L:ℝ,0<L∧∀l>L,∀(W:WeylBackground (P.withHarmonic l)) (C:AnalyticIncomingSource (P.withHarmonic l)),
      ∀χ:ℝ,Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 χ)→χ≤κ:=by
  obtain ⟨L,Lp,H⟩:=actual_high_angular_finite_critical_Robin B dp tip bgQ κ
  refine ⟨L,Lp,?_⟩
  intro l hl W C χ e
  obtain ⟨χ₀,upper,left,_⟩:=H l hl W C
  have eq:=tendsto_nhds_unique e left
  exact eq.trans_le upper

theorem actual_high_angular_critical_coupling_atBot {P:PhysicalWeylProblem} (B:WeylBackground P)
    (dp:∀r>P.R,0<P.d r)
    {h:ℝ} (tip:Tendsto (fun r=>Angular.Tip.forceRatio
      (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r)) (𝓝[>]P.R) (𝓝 h))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    {χ:ℝ→ℝ}
    (physical:∀ᶠ l:ℝ in atTop,∃(W:WeylBackground (P.withHarmonic l))
      (C:AnalyticIncomingSource (P.withHarmonic l)),
      Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 (χ l))):
    Tendsto χ atTop atBot:=by
  apply tendsto_atBot.2
  intro κ
  obtain ⟨L,_,H⟩:=actual_high_angular_any_static_threshold_bound B dp tip bgQ κ
  filter_upwards [eventually_gt_atTop L,physical] with l hl ⟨W,C,e⟩
  exact H l hl W C (χ l) e

#print axioms actual_high_angular_critical_coupling_atBot
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
