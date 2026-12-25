import AdS4CFT3.ThermalHairHomogeneousActualOpticalBoundaryClock
import AdS4CFT3.ThermalHairHomogeneousStrongBFSubtraction

/-!
# The actual optical-to-advanced phase has negligible BF-log drift

A finite optical boundary time τInf changes the scalar normalization
by exp(-z τInf), not by a frequency-dependent radial source mixing.
The true 2/r optical tail controls the complex exponential difference
by an explicit O(r^-1) estimate. Its product with the physical BF
logarithm tends to zero. Thus no unnoticed finite β shift is
introduced by the ingoing coordinate transformation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

def advancedBoundaryPhase (z:ℂ) (τ:ℝ→ℝ) (r:ℝ):ℂ:=Complex.exp (-z*(τ r:ℂ))

theorem actual_advanced_boundary_phase_rate {τ:ℝ→ℝ} {τInf:ℝ}
    {a:ℝ} (a0:0<a) (tail:∀r≥a,0≤τInf-τ r∧τInf-τ r≤2/r) (z:ℂ):
    ∃C b:ℝ,0≤C∧0<b∧∀r≥b,‖advancedBoundaryPhase z τ r-Complex.exp (-z*(τInf:ℂ))‖≤C/r:=by
  let b:=max a (2*‖z‖+1)
  have bp:0<b:=a0.trans_le (le_max_left _ _)
  let c:=Complex.exp (-z*(τInf:ℂ))
  let C:=4*‖c‖*‖z‖
  have Cp:0≤C:=by dsimp [C];positivity
  refine ⟨C,b,Cp,bp,?_⟩
  intro r hr
  have ra:a≤r:=(le_max_left _ _).trans hr
  have rp:=bp.trans_le hr
  obtain ⟨lo,hi⟩:=tail r ra
  let δ:=z*((τInf-τ r:ℝ):ℂ)
  have D:‖δ‖≤2*‖z‖/r:=by
    unfold δ
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg lo]
    calc
      _ ≤ ‖z‖*(2/r):=mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ = _ :=by ring
  have h:‖δ‖≤1:=D.trans ((div_le_iff₀ rp).mpr (by
    have q:2*‖z‖+1≤r:=(le_max_right _ _).trans hr
    linarith))
  have identity:advancedBoundaryPhase z τ r-c=c*(Complex.exp δ-1):=by
    unfold advancedBoundaryPhase c δ
    rw [mul_sub,mul_one,←Complex.exp_add]
    push_cast
    congr 1
    congr 1
    ring
  rw [identity,norm_mul]
  calc
    _ ≤ ‖c‖*(2*‖δ‖):=mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le h) (norm_nonneg _)
    _ ≤ ‖c‖*(2*(2*‖z‖/r)):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left D (by norm_num)) (norm_nonneg _)
    _ = C/r:=by unfold C;ring

theorem actual_advanced_BF_phase_log_negligible
    {μ:ℝ} (mp:0<μ) {τ:ℝ→ℝ} {τInf:ℝ} {a:ℝ} (a0:0<a)
    (tail:∀r≥a,0≤τInf-τ r∧τInf-τ r≤2/r) (z:ℂ):
    Tendsto (fun r=>dynBFLog μ r*(advancedBoundaryPhase z τ r-Complex.exp (-z*(τInf:ℂ)))) atTop (𝓝 0):=by
  obtain ⟨C,b,Cp,bp,H⟩:=actual_advanced_boundary_phase_rate a0 tail z
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have L:Tendsto (fun r:ℝ=>C/(Real.sqrt r)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp Real.tendsto_sqrt_atTop).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [eventually_ge_atTop b,actual_BF_log_sqrt_bound mp] with r hr lb
  have rp:=bp.trans_le hr
  have sp:=Real.sqrt_pos.mpr rp
  rw [norm_mul]
  calc
    _ ≤ Real.sqrt r*(C/r):=mul_le_mul lb (H r hr) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = C/Real.sqrt r:=by field_simp [sp.ne',rp.ne'];nlinarith [Real.sq_sqrt rp.le]

theorem ActualHomogeneousJostData.actual_advanced_boundary_phase_limits
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {τInf:ℝ} (L:Tendsto τ atTop (𝓝 τInf)) (z:ℂ):
    Tendsto (advancedBoundaryPhase z τ) atTop (𝓝 (Complex.exp (-z*(τInf:ℂ))))∧
    Tendsto (fun r=>dynBFLog P.mu r*(advancedBoundaryPhase z τ r-Complex.exp (-z*(τInf:ℂ)))) atTop (𝓝 0):=by
  have Q:=Complex.continuous_ofReal.continuousAt.tendsto.comp L
  have E:=Complex.continuous_exp.continuousAt.tendsto.comp (Q.const_mul (-z))
  obtain ⟨a,ap,H⟩:=J.actual_optical_boundary_clock_rate B L
  have a0:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap)
  exact ⟨E,actual_advanced_BF_phase_log_negligible B.mupos a0 H z⟩

#print axioms actual_advanced_BF_phase_log_negligible
#print axioms ActualHomogeneousJostData.actual_advanced_boundary_phase_limits
end AdS4CFT3.Scalar.Thermal.Homogeneous
