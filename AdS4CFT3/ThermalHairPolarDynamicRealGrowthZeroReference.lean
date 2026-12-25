import AdS4CFT3.ThermalHairPolarDynamicActualRealGrowthBound
import AdS4CFT3.ThermalHairPolarDynamicZeroSpectralPotential

/-! # Natural z² real-growth bound from the exact physical V₀
The algebraic reference shift is removed from the growth bound:
if the actual BF-deformed V₀ is at least −c W, the true physical
real-growth mode vanishes whenever z²>c.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology
variable {R:ℝ} {d s Z p b M:ℝ→ℝ} {γ lam z:ℝ}
theorem actual_real_growth_zero_reference_bound
    (G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    {w:ℝ→Cell} (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam z w)
    (gp:0<γ) (lp:0<lam) (zp:0<z)
    (dp:∀r>R,0<d r) (sp:∀r>R,0<s r) (ep:∀r>R,0<ellR r (d r) (s r) (Z r) lam)
    {D k:ℝ} (Dp:0<D) (kp:0<k)
    (dz:Tendsto (realLift d) (𝓝[>]R) (𝓝 (D:ℂ))) (sz:Tendsto (realLift s) (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto (realLift Z) (𝓝[>]R) (𝓝 (k:ℂ)))
    (irPhase:∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r i)
      (𝓝[>]R) (𝓝 0))
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    {log weight:ℝ→ℂ} (L:BoundaryWeight log weight) {h j β:ℂ}
    (MT:MetricTrace z w 0 h j) (BF:BFPacket log weight (realLift s) w 0 β)
    (force:Tendsto (fun r:ℝ=>(r:ℂ)*(b r:ℂ)) atTop (𝓝 0))
    {c:ℝ} (g:c<z^2)
    (lower:∀r>R,∀X W,
      potentialEnergy (fullShiftBlocks (physicalZeroSpectralBlocks d s Z p b M γ lam r)
       (physicalBFShift d s Z γ lam r) (shiftDerivative (physicalBFShift d s Z γ lam) r)) X W≥
        -c*weightEnergy (physicalSpectralWeight d s Z p γ lam r) X W):
    ∀r>R,w r=0:=by
  have lower' (r:ℝ) (hr:R<r) (X Y:ℂ):
      potentialEnergy (fullShiftBlocks (referenceBlocks d s Z p b M γ lam r)
        (physicalBFShift d s Z γ lam r) (shiftDerivative (physicalBFShift d s Z γ lam) r)) X Y≥
      -(c-1)*weightEnergy (physicalSpectralWeight d s Z p γ lam r) X Y:=
    zero_reference_deformed_comparison _ _ _ _ c (lower r hr) X Y
  exact actual_real_growth_bound G B S W gp lp zp dp sp ep Dp kp dz sz Zz irPhase U L MT BF force
    (by linarith) lower'

#print axioms actual_real_growth_zero_reference_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
