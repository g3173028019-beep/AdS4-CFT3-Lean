import AdS4CFT3.ThermalHairPolarDynamicPhysicalWeylPackets
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularExterior
import AdS4CFT3.ThermalHairPolarDynamicActualRobinOffaxis

/-!
# True high-angle growing-half-plane exclusion within one compact physical family

Only the angular eigenvalue changes. The finite-haired
background, mixed scalar Robin parameter and physical tip
force quotient stay fixed. Combining the checked exact
large-angular real-potential theorem with the checked
arbitrary-angular complex sign gives the uniform full
growing-half-plane result in this family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

def PhysicalWeylProblem.withHarmonic (P:PhysicalWeylProblem) (l:ℝ):PhysicalWeylProblem:={P with lam:=l}

theorem WeylBackground.full_growth_real {P:PhysicalWeylProblem} (B:WeylBackground P)
    {κ:ℝ} {z:ℂ} (zr:0<z.re) (W:RealRobinMode P κ z):z.im=0:=by
  by_contra zi
  obtain ⟨α,w,W,N⟩:=W
  have V:=actual_robin_offaxis_growth_exclusion B.jets B.geom B.smooth B.gpos B.lampos B.exterior
    B.lapse B.ell B.metricInfinity B.gradientRate B.mupos zr zi W.onShell W.incoming W.metric ⟨α,W.BF⟩
  obtain ⟨r,hr,h⟩:=N
  exact h (V r hr)

theorem actual_high_angular_real_Robin_entire_halfplane {P:PhysicalWeylProblem} (B:WeylBackground P)
    {κ a h₀:ℝ} (ra:P.R<a) (cut:∀r≥a,0<robinEll P.mu κ r)
    (dp:∀r>P.R,0<P.d r)
    (strong:Tendsto (fun r=>Angular.Tip.forceRatio (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r))
      (𝓝[>]P.R) (𝓝 h₀))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    ∃L:ℝ,0<L∧∀l>L,∀C:WeylBackground (P.withHarmonic l),
      ∀z:ℂ,0<z.re→¬RealRobinMode (P.withHarmonic l) κ z:=by
  obtain ⟨L,L0,high⟩:=Angular.actual_high_angular_Robin_no_real_growth B.gpos B.exterior dp ra B.mupos cut
    strong B.metricInfinity B.gradientRate bgQ
  refine ⟨L,L0,?_⟩
  intro l hl C z zr W
  have zi:=C.full_growth_real zr W
  have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
  rw [←eq] at W
  obtain ⟨α,w,W,N⟩:=W
  have V:=high l hl C.jets C.geom C.smooth C.exterior C.ell z.re zr w W.onShell
    W.incoming W.metric ⟨α,W.BF⟩
  obtain ⟨r,hr,ne⟩:=N
  exact ne (V r hr)

#print axioms actual_high_angular_real_Robin_entire_halfplane
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
