import AdS4CFT3.ThermalHairPolarDynamicActualTipForceRegularity
import AdS4CFT3.ThermalHairPolarDynamicPhysicalAngularFamily

/-!
# Full growing-half-plane large-harmonic exclusion for smooth finite hair

For a regular nonextremal background with finite scalar
gradient p and finite derivative p′ at the true tip, the
force quotient required by the actual high-angular
potential theorem follows from the true background KG
equation, rather than being a separate asymptotic
assumption. Other physical ultraviolet, metric and
positive exterior inputs remain unchanged.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem actual_smooth_tip_high_angular_no_complex_growth {P:PhysicalWeylProblem} (B:WeylBackground P)
    {κ a p₀ p₁:ℝ} {v:ℝ→ℝ}
    (ra:P.R<a) (cut:∀r≥a,0<robinEll P.mu κ r) (dp:∀r>P.R,0<P.d r)
    (J:∀r>P.R,HasDerivAt P.p (v r) r)
    (pt:Tendsto P.p (𝓝[>]P.R) (𝓝 p₀))
    (vt:Tendsto v (𝓝[>]P.R) (𝓝 p₁))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    ∃L:ℝ,0<L∧∀l>L,∀C:WeylBackground (P.withHarmonic l),
      ∀z:ℂ,0<z.re→¬RealRobinMode (P.withHarmonic l) κ z:=by
  have sn(r:ℝ)(hr:P.R<r):P.s r≠0:=by
    have h:=B.exterior.speed r hr
    change 0<P.s r/r^2 at h
    exact ((div_pos_iff_of_pos_right (sq_pos_of_pos (B.exterior.radius.trans hr))).mp h).ne'
  have strong:=Angular.actual_smooth_gradient_force_ratio_limit (l:=P.lam)
    B.geom B.exterior.radius sn J pt vt
  exact actual_high_angular_real_Robin_entire_halfplane B ra cut dp strong bgQ

#print axioms actual_smooth_tip_high_angular_no_complex_growth
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
