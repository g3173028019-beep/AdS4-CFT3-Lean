import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularUV
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularTip
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularNoGrowth

/-!
# Whole-exterior high-harmonic real Robin stability criterion

This is a conditional classical finite-hair result in the
actual compact hyperbolic polar sector, not a planar
hydrodynamic limit. The finite strong force quotient at
the tip is an explicit sufficient regularity input. The
physical cutoff is chosen to avoid the logarithmic pole.
The theorem leaves low angular harmonics, possible
frequency-axis issues, and quantum corrections untouched.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set Complex
open scoped Topology

theorem actual_high_angular_Robin_exterior
    {R g l μ κ a:ℝ} {d s Z p b M:ℝ→ℝ}
    (gp:0<g) (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dp:∀r>R,0<d r) (ra:R<a) (mp:0<μ) (cut:∀r≥a,0<robinEll μ κ r)
    {h0:ℝ} (Strong:Tendsto (fun r=>Tip.forceRatio (physicalBackground d s Z p b M g r))
      (𝓝[>]R) (𝓝 h0)):
    ∃ L:ℝ,0<L ∧ ∀lam>L,∀r>R,
      let A:=robinReference (physicalPath d s Z p b M g lam r) r (robinTheta μ κ a r) (robinTau μ κ a r)
      0<A.v11 ∧ 0<A.v11*A.v22-A.v12^2:=by
  have T:ContinuousOn (robinTheta μ κ a) (Ioi R):=fun r hr=>
    (robinTheta_C1_exterior H.radius mp cut r hr).continuousAt.continuousWithinAt
  have D:=robinTau_continuous_exterior H.radius mp cut
  have UV:=actual_angular_uv_positive gp H mp ra cut
  have IR:=Tip.actual_angular_tip_positive (μ:=μ) (κ:=κ) gp H dp ra Strong
  exact actual_high_angular_all_radius gp H dp T D UV IR

/-- For every sufficiently large true compact angular eigenvalue,
all real positive growth frequencies are excluded on the exact
OnShell five-field perturbation, provided the same background
admits the stated physical chart and strong BF/end conditions. -/
theorem actual_high_angular_Robin_no_real_growth
    {R g l μ κ a:ℝ} {d s Z p b M:ℝ→ℝ}
    (gp:0<g) (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dp:∀r>R,0<d r) (ra:R<a) (mp:0<μ) (cut:∀r≥a,0<robinEll μ κ r)
    {h0:ℝ} (Strong:Tendsto (fun r=>Tip.forceRatio (physicalBackground d s Z p b M g r))
      (𝓝[>]R) (𝓝 h0))
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bgP:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 4)) atTop (𝓝 0)):
    ∃ L:ℝ,0<L ∧ ∀lam>L,
      ∀(G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
      (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
      (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
      (Hlam:FiniteHairExterior R g lam (physicalCoordinates d s Z p b M g lam))
      (en:∀r>R,ell r (d r) (s r) (Z r) lam≠0),
      ∀z:ℝ,0<z→∀w:ℝ→Cell,
      OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g lam z w →
      (∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift d) (realLift s) (realLift Z)
        (realLift p) (realLift b) g lam z w r i) (𝓝[>]R) (𝓝 0)) →
      (∃h j:ℂ,MetricTrace z w 0 h j) →
      (∃α:ℂ,BFPacket (dynBFLog μ) dynBFWeight (realLift s) w α ((κ:ℂ)*α)) →
      ∀r>R,w r=0:=by
  obtain ⟨L,Lp,V⟩:=actual_high_angular_Robin_exterior gp H dp ra mp cut Strong
  refine ⟨L,Lp,?_⟩
  intro lam hl G B S Hl en z zp w W ir MT BF
  have lp:=Lp.trans hl
  have pL:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g lam r 3)) atTop (𝓝 0):=by
    apply bgP.congr'
    filter_upwards with r
    rfl
  have qL:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g lam r 4)) atTop (𝓝 0):=by
    apply bgQ.congr'
    filter_upwards with r
    rfl
  exact UVScale.actual_real_robin_no_growth_of_positive_potential G B S gp lp Hl
    (fun r hr=>(dp r hr).ne') en U pL qL mp ra cut (V lam hl) zp W ir MT BF

#print axioms actual_high_angular_Robin_exterior
#print axioms actual_high_angular_Robin_no_real_growth
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
