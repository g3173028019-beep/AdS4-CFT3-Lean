import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularExterior
import AdS4CFT3.ThermalHairPolarDynamicUVPhysicalJets

/-!
# Smooth nonextremal scalar gradient yields the required finite force quotient

The stronger-looking large-angular tip condition h=qforce/F
is exactly a regular scalar-gradient jet by the actual
Einstein–KG gradient equation. A physically smooth p=φ′
with finite p and p′ at the horizon therefore satisfies
it with explicit limit γR⁴ p₀³−2R²p₀−R³p′₀. No independent
assumption about cancellation of the apparent 1/F pole is
needed once these real background derivatives are known.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Set Filter Complex
open scoped Topology

theorem physical_force_ratio_readout (r:ℝ) (d s Z p b M:ℝ→ℝ) (g l:ℝ)
    (rn:r≠0) (sn:s r≠0):
    Tip.forceRatio (physicalBackground d s Z p b M g r)=
      g*r^4*(p r)^3-PDot (physicalPath d s Z p b M g l r):=by
  rw [←physical_background_from_fixed d s Z p b M g l r]
  unfold Tip.forceRatio qforce PDot
  rw [excess_exact]
  dsimp [data,fromFixedCoordinates,physicalPath,physicalData,physicalCoordinates,toCoordinates,E,ellR]
  field_simp [rn,sn] <;> ring

theorem actual_force_ratio_of_gradient_jet {R:ℝ} {d s Z p b M:ℝ→ℝ} {g l:ℝ}
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) g)
    {r v:ℝ} (rr:R<r) (rn:r≠0) (sn:s r≠0)
    (J:HasDerivAt p v r):
    Tip.forceRatio (physicalBackground d s Z p b M g r)=
      g*r^4*(p r)^3-2*r^2*p r-r^3*v:=by
  have K:=actual_compact_jets (l:=l) G rr rn sn
  have D:=K.gradient
  have E:=((hasDerivAt_id' r).fun_pow 2).fun_mul J
  change HasDerivAt (fun t:ℝ=>t^2*p t) (PDot (physicalPath d s Z p b M g l r)/r) r at D
  have eq:=D.unique E
  have val:PDot (physicalPath d s Z p b M g l r)=2*r^2*p r+r^3*v:=by
    field_simp [rn] at eq
    linear_combination eq
  rw [physical_force_ratio_readout r d s Z p b M g l rn sn,val]
  ring

theorem actual_smooth_gradient_force_ratio_limit {R:ℝ} {d s Z p b M v:ℝ→ℝ} {g l p₀ v₀:ℝ}
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) g)
    (rp:0<R) (speed:∀r>R,s r≠0)
    (J:∀r>R,HasDerivAt p (v r) r)
    (P:Tendsto p (𝓝[>]R) (𝓝 p₀)) (V:Tendsto v (𝓝[>]R) (𝓝 v₀)):
    Tendsto (fun r=>Tip.forceRatio (physicalBackground d s Z p b M g r))
      (𝓝[>]R) (𝓝 (g*R^4*p₀^3-2*R^2*p₀-R^3*v₀)):=by
  have T:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=nhdsWithin_le_nhds
  have L:=(((((T.pow 4).const_mul g).mul (P.pow 3)).sub
    (((T.pow 2).const_mul 2).mul P)).sub ((T.pow 3).mul V))
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (actual_force_ratio_of_gradient_jet (l:=l) G hr (rp.trans hr).ne' (speed r hr) (J r hr)).symm

#print axioms actual_smooth_gradient_force_ratio_limit
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
