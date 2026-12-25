import AdS4CFT3.ThermalHairBaldBFCurrentComplexBFTrace

/-! # Actual complex scalar cells obey the real BF exclusion componentwise

The physical radial equation coefficients at real
growth frequency are real on the bald saddle. Any real
linear projection of the original complex scalar cells
therefore obeys the checked real master and exact strong
BF trace. Real and imaginary projections eliminate the
whole complex scalar sector, without assuming a real
basis for the actual incoming system.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Complex Real
open Polar.Flux Polar.Flux.DynamicChart
open scoped Topology

theorem current_bald_complex_scalar_no_Robin {red flux:ℝ→ℝ} (Ref:UnitConstantBFReference red flux)
    {lam z μ κ:ℝ} {w:ℝ→Cell} {α β v0:ℂ}
    (lp:0<lam) (zp:0≤z) (mp:0<μ)
    (kp:3*Real.log 2+Real.log μ≤κ)
    (A:CurrentBaldScalarComplexRows lam z w)
    (V:Tendsto (fun r=>w r 3) (𝓝[>](1:ℝ)) (𝓝 v0))
    (N:Tendsto (fun r=>w r 4) (𝓝[>](1:ℝ)) (𝓝 0))
    (B:BFPacket (dynBFLog μ) dynBFWeight Bald.speed w α β)
    (robin:(κ:ℂ)*α=β):
    ∀r>1,w r 3=0∧w r 4=0:=by
  have all(L:ℂ→L[ℝ]ℝ):∀r>1,L (w r 3)=0∧L (w r 4)=0:=by
    have z0:L 0=0:=map_zero L
    have N0:=L.continuous.continuousAt.tendsto.comp N
    rw [z0] at N0
    have eq:=congrArg L robin
    rw [realLinear_scalar_mul] at eq
    exact current_real_scalar_no_Robin Ref lp zp mp kp (current_bald_real_projection_rows A L)
      (L.continuous.continuousAt.tendsto.comp V) N0 (current_bald_BF_real_projection_trace B L) eq
  intro r hr
  obtain ⟨R0,R1⟩:=all Complex.reCLM r hr
  obtain ⟨I0,I1⟩:=all Complex.imCLM r hr
  constructor <;> apply Complex.ext <;> first | exact R0 | exact R1 | exact I0 | exact I1

#print axioms current_bald_complex_scalar_no_Robin
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced

