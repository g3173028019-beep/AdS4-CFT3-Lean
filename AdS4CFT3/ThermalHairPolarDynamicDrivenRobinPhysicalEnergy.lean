import AdS4CFT3.ThermalHairPolarDynamicDrivenRobinOriginalEnergy
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularNoGrowth

/-!
# The actual original five-field driven Robin boundary energy

The true raw scalar BF traces and zero metric source
readouts of the original finite-hair equation give
the complete shifted canonical real UV limit
2γ Re(conj α(κ α−β)). Neither a probe scalar
approximation nor a source-free Robin relation is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex ComplexConjugate
open scoped Topology
variable {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
theorem actual_driven_robin_UV_original_phase
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bgP:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 4)) atTop (𝓝 0))
    {z:ℂ} (zn:z≠0) {μ κ a:ℝ} (mp:0<μ) {w:ℝ→Cell} {h j α β:ℂ}
    (MT:MetricTrace z w 0 h j)
    (BF:BFPacket (dynBFLog μ) dynBFWeight (realLift s) w α β):
    Tendsto (fun r=>pairEnergy (fullShift
      (runningRobinShift (physicalPath d s Z p b M g l) (robinTheta μ κ a) r)
      (actualReducedPhase d s Z p b g l z w r))) atTop (𝓝 (2*g*(conj α*((κ:ℂ)*α-β)).re)):=by
  let x:=physicalCoordinates d s Z p b M g l
  let q:=physicalPath d s Z p b M g l
  let v:=fun r:ℝ=>read r (s r) (p r) z (w r)
  have l2:l+2≠0:=(show 0<l+2 by linarith).ne'
  have src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (v r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 β):=by
    apply BF.response.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [physical_normalized_data,show rawBFValue (q r) r (v r)=fieldX dynBFWeight w r from
      (actual_robin_raw_trace_readout r z w (G.background.radius.trans hr).ne').1]
    rfl
  have normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (v r)-α)) atTop (𝓝 0):=by
    apply BF.normal.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [physical_normalized_data,show rawBFNormal (q r) r (v r)=fieldN dynBFWeight (realLift s) w r from
      (actual_robin_raw_trace_readout r z w (G.background.radius.trans hr).ne').2]
    rfl
  have area:Tendsto (fun r:ℝ=>(r:ℂ)*(v r).area) atTop (𝓝 (-h/2)):=by
    simpa [v,read] using MT.size
  have geom:Tendsto (fun r=>(v r).grav) atTop (𝓝 (-h/2-j/(2*z))):=uv_grav_coordinate U zn MT
  have rho:∀ᶠ r in atTop,x r 5=(r⁻¹)^2:=Eventually.of_forall (fun r=>rfl)
  have GM:=original_robin_grav_momentum_from_physical_trace (z:=z) gp.ne' lp.ne' l2 mp
    H.uv rho src normal area geom
  have UV:=original_driven_Robin_pair_uv_limit (κ:=κ) (a:=a) (z:=z) gp.ne' lp.ne' l2 mp
    H.uv rho bgP bgQ src normal geom area GM
  apply UV.congr'
  filter_upwards [eventually_gt_atTop R] with r hr
  rw [physical_normalized_data,←original_robin_pair_eq_shifted_energy,
    actual_robin_original_canonical_eq r z w (G.background.radius.trans hr).ne']
  rfl

#print axioms actual_driven_robin_UV_original_phase
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
