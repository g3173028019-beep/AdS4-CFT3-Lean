import AdS4CFT3.ThermalHairHomogeneousFreeQuotientStateNondegeneracy
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualNormalization
import AdS4CFT3.ThermalHairHomogeneousGenuineHorizonChartObservation

/-! # Canonical scalar state response is nondegenerate on a genuine near-bald free quotient family

The correctly normalized true physical horizon chart (aH,R) is
locally invertible at nonzero sufficiently small amplitude.
The actual area entropy and physical BF source are the explicit
free-quotient extensive readouts. If the actual physical chart
observation is obtained from two independent nonlinear branches
through that state, the canonical α_a cannot vanish: the actual
physical state map has an ordinary differentiable local inverse.

The original normalized Banach profile evaluation and its true
nearby extensive readout are explicit hypotheses. This theorem
does not replace the old qFreeState construction by an assumed
abstract static solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem free_quotient_genuine_chart_state_nondegenerate_near_bald
    {H₀ c₀:ℝ} {W:(ℝ×ℝ)→ℝ} (hp:0<H₀)
    (C:ContDiffAt ℝ 1 W (0,c₀))
    {vol G N:ℝ} (vp:0<vol) (gp:0<G):
    let H:=freeQuotientTipNormalization H₀ W
    let Φ:=freeQuotientPhysicalHorizonChart H
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),z.1≠0→
      ∀(F S:(ℝ×ℝ)→(ℝ×ℝ)) (Gibbs:(ℝ×ℝ)→ℝ),
      ∀O:GenuineHorizonChartObservation N F S Gibbs (Φ z),
      DifferentiableAt ℝ F (Φ z)→DifferentiableAt ℝ S (Φ z)→
      (∀ᶠ y in 𝓝 z,S (Φ y)=freeQuotientExtensiveStateChart vol G y)→O.response.αa≠0:=by
  let H:=freeQuotientTipNormalization H₀ W
  let Φ:=freeQuotientPhysicalHorizonChart H
  have HC:=free_quotient_tip_normalization_C1 (H₀:=H₀) C
  have inv:=free_quotient_actual_normalization_horizon_inverse_near_bald hp C
  filter_upwards [inv,HC.eventually (by norm_num)] with z e C0
  intro zn F S Gibbs O DF DS read
  rcases z with ⟨a,c⟩
  obtain ⟨p,h,h0,hL,hR,hC⟩:=e zn
  have FC:ContDiffAt ℝ 1 Φ (a,c):=free_quotient_physical_horizon_chart_C1 C0 p
  have SD:HasFDerivAt S (O.response.horizonStateJacobian O.p O.u) (Φ (a,c)):=(O.actual_horizon_chart_jets DF DS).2
  exact actual_raw_quotient_horizon_state_response_alpha_nonzero vp gp zn p FC h0 hC.continuousAt hR read O.response SD

#print axioms free_quotient_genuine_chart_state_nondegenerate_near_bald
end AdS4CFT3.Scalar.Thermal.Homogeneous
