import AdS4CFT3.DiskQESAngularStateResponseSqrtStrength
import AdS4CFT3.DiskQESAngularStateZeroModeNormTrace
import AdS4CFT3.DiskQESAngularStateForceDirectPhysicalCutoff

/-!
# Actual quantitative full state-height response on the physical chart
Combine the true regular measured radial state response,
the actual positive Fourier spectral smoothing, and the
exact uniformly reconstructed measured class. The physical
pointwise height has a weighted UV supremum response norm
controlled linearly by the actual L² state force, including
arbitrarily small forces and the exact zero response.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def stateResponseTraceConstant : ℝ :=
  8*sqrt (2*π)/(2*π)+4*(π/8+positiveReciprocalSquareSum)/π

theorem state_response_trace_constant_nonneg : 0≤stateResponseTraceConstant := by
  unfold stateResponseTraceConstant
  have P:=positive_reciprocal_square_nonneg
  positivity

theorem actual_periodic_state_height_norm_trace {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) (F : DiskGradientL2):
    let u:=periodicHeightForce H P F
    let z:=periodicHeightOperator H P u
    ∃h:ℝ×ℝ→ℝ,Measurable h ∧ h=ᵐ[diskMeasure] z ∧
      ∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤stateResponseTraceConstant*‖F‖*t*sqrt t := by
  classical
  dsimp only
  let u:=periodicHeightForce H P F
  let z:=periodicHeightOperator H P u
  have L:∀β:ℝ,∀q:ℕ+,∃v:ℝ→ℝ,ClosedMeasuredStateMode q.val (weakPointwiseCosMoment F q.val β)
      (weakPointwiseCosMoment z q.val β) (weakPointwiseCosMoment (weakUnweightedR u.1) q.val β) v:=
    fun β q=>actual_state_positive_mode_complete H P F q.val q.pos β
  choose v V using L 0
  choose w W using L (0-π/2)
  obtain ⟨m,MC,MM,B⟩:=actual_state_zero_mode_closed_norm_trace H P F
  let C:=8*sqrt (2*π)*‖F‖
  have C0:0≤C:=by unfold C;positivity
  let e:=fun q:ℕ+=>statePairEnvelope q.val (v q) (w q)
  have S:=actual_state_mode_pair_sqrt_summable H P F v w V W
  have S0:Summable e:=S.div_const π
  obtain ⟨MH,U,D,D0,TB⟩:=actual_state_uniform_fourier_trace V W S0 MC C0 B
  let h:=actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w
  have E:h=ᵐ[diskMeasure] z:=
    actual_state_uniform_height_identified U MH D0 TB MM (fun q=>(V q).measured) (fun q=>(W q).measured)
  have TQ:=positive_frequency_pair_scaled_sqrt_strength _ _ (fun q=>(V q).energyNonneg) (fun q=>(W q).energyNonneg)
    (actual_state_mode_pair_energy_summable H P F v w V W) (norm_nonneg F) (by positivity : 0≤π/4)
    (actual_state_response_positive_spectral_strength H P F v w V W)
  have Q0:(∑'q,e q)≤(π/8+positiveReciprocalSquareSum)*‖F‖/π:=by
    unfold e statePairEnvelope
    rw [tsum_div_const]
    apply div_le_div_of_nonneg_right _ pi_pos.le
    convert TQ using 1 <;>ring
  refine ⟨h,MH,E,?_⟩
  intro t T φ
  have X:(t,φ)∈infinitePhysicalChart:=⟨T,mem_univ _⟩
  have P0:∀q:ℕ+,|physicalPhasePairGraph q.val (v q) (w q) t φ|≤4*e q*t*sqrt t:=
    fun q=>actual_state_pair_global_trace_bound (V q) (W q) T φ
  have A:Summable (fun q:ℕ+=>‖physicalPhasePairGraph q.val (v q) (w q) t φ‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun q=>by rw [Real.norm_eq_abs];exact P0 q)
      (((S0.mul_left 4).mul_right t).mul_right (sqrt t))
  have K:|actualPositiveFourierHeight v w (t,φ)|≤4*(∑'q,e q)*t*sqrt t:=by
    rw [←Real.norm_eq_abs]
    unfold actualPositiveFourierHeight
    apply (norm_tsum_le_tsum_norm A).trans
    have Z:=A.tsum_le_tsum (fun q=>by rw [Real.norm_eq_abs];exact P0 q)
      (((S0.mul_left 4).mul_right t).mul_right (sqrt t))
    rw [tsum_mul_right,tsum_mul_right,tsum_mul_left] at Z
    exact Z
  have M:|m t/(2*π)|≤C/(2*π)*t*sqrt t:=by
    rw [abs_div,abs_of_pos two_pi_pos]
    exact (div_le_div_of_nonneg_right (B t T) two_pi_pos.le).trans_eq (by unfold C;ring)
  have Q1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Q0 (by norm_num : 0≤(4:ℝ)))
    (mul_nonneg T.1 (sqrt_nonneg t))
  unfold h actualFullUniformFourierHeight
  simp only [Set.piecewise,if_pos X]
  have H0:=abs_add_le (m t/(2*π)) (actualPositiveFourierHeight v w (t,φ))
  change |m t/(2*π)+actualPositiveFourierHeight v w (t,φ)|≤_
  have K1:|actualPositiveFourierHeight v w (t,φ)|≤4*((π/8+positiveReciprocalSquareSum)*‖F‖/π)*(t*sqrt t):=
    K.trans (by simpa only [mul_assoc] using Q1)
  calc
    _≤_:=H0
    _≤C/(2*π)*t*sqrt t+4*((π/8+positiveReciprocalSquareSum)*‖F‖/π)*(t*sqrt t):=add_le_add M K1
    _=_:=by unfold C stateResponseTraceConstant;field_simp [pi_ne_zero] <;>ring

#print axioms actual_periodic_state_height_norm_trace
end AdS4CFT3.DiskQES.Angular
