import AdS4CFT3.ThermalHairPolarHorizonEquations

/-!
# The two free input traces and the forced normal slopes of the even family

This endpoint quantifies over solutions of the already derived exterior
polar rows on the original ordered background. It computes all indicated
horizon jets from the supplied finite values of the two physical waves,
without assuming perturbation second derivatives have limits. It neither
assumes nor proves that arbitrary pairs extend to a normalizable
boundary state.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Polar Filter Set
open scoped Topology

theorem actual_ordered_longitudinal_indicial (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let S:=qArealSpeed D (qThermalHessianF g γ a)
    let Φ:=qThermalHessianPhi g γ a;let v0:=qPVC id (qTY g γ) a 1
    let p:=qVUC id (qTY g γ) a 1*(-2/R);let d:=qOrderedHorizonLapse g γ a
    let k:=4*Real.pi*qMatchedTemperature g γ a;let dp:=d*(γ*R*p^2)
    let pp:=secondTip g γ R k d v0 p
    ∀ (z : ℂ) (lam : ℝ),0≤z.re → 0<lam → ∀ (X Y c v : ℝ→ℂ) (xH yH cH cpH vH vpH : ℂ),
      AdvancedExterior g γ R lam D S Φ X Y c v z → RegularTraces R X Y c v xH yH cH cpH vH vpH →
      xH=incomingX R d lam k z cH ∧
      cpH=angularTipSlope R d k lam γ dp (qPotentialD g v0) z xH cH vH ∧
      vpH=scalarTipSlope R d k lam γ p pp dp (qPotentialD g v0) (profileMass g v0) z xH vH ∧
      yH=gaugeTip k γ p z cpH vH := by
  filter_upwards [actual_ordered_polar_background g γ,actual_ordered_shear_geometry g γ,qThermal_path g γ] with a A G P
  dsimp only
  intro z lam hz hp X Y c v xH yH cH cpH vH vpH E T
  have d:0<qOrderedHorizonLapse g γ a:=Real.exp_pos _
  have J:=physical_regular_indicial A G d.ne' (fun r e=>P.2.self_of_nhds.scalar r e)
    (qWPV_value_limitH (a:=id) (qTY g γ) P.1.radius)
    (qWPV_deriv_limitH (a:=id) (qTY g γ) P.1.radius) E T
  exact (regular_jets_iff A.radius d hp G.optical.nonextreme _ _ _ _ _ _ hz _ _ _ _ _ _).mp J

#print axioms actual_ordered_longitudinal_indicial
end AdS4CFT3.Scalar.Thermal
