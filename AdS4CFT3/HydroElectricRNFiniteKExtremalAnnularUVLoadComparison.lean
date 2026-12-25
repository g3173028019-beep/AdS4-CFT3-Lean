import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularLoadComparison
/-!
# Uniform physical load sensitivity of the true UV field and slope

The normal derivative is itself the actual endpoint integral,
so the true radial comparison controls both boundary traces.
This supplies simultaneous UV convergence at fixed nonzero
causal frequency, even where a change of momentum modifies
the physical incoming horizon condition.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal AdS4CFT3.Scalar.Thermal Jost

theorem actual_annular_UV_load_field_difference (A B:ExtremalLoadData) {ρ:ℝ} (R:0≤ρ)
    (D:∀x∈Ioc (0:ℝ) 1,‖A.V x-B.V x‖≤ρ) {s:ℂ} (S:s∈closedPuncturedRight)
    {r:ℝ} (r0:0<r) (a:A.M/(‖s‖*r)≤1/2) (b:B.M/(‖s‖*r)≤1/2)
    (H:ℂ):
    ‖annularUVField A H s-annularUVField B H s‖≤4*ρ*‖H‖/(‖s‖*r)*weight r 0 1:=
  actual_annular_load_difference A B R D S r0 a b H (by norm_num)

theorem actual_annular_UV_load_slope_difference (A B:ExtremalLoadData) {ρ:ℝ} (R:0≤ρ)
    (D:∀x∈Ioc (0:ℝ) 1,‖A.V x-B.V x‖≤ρ) {s:ℂ} (S:s∈closedPuncturedRight)
    {r:ℝ} (r0:0<r) (a:A.M/(‖s‖*r)≤1/2) (b:B.M/(‖s‖*r)≤1/2)
    (H:ℂ):
    ‖annularUVSlope A H s-annularUVSlope B H s‖≤
      A.M*(4*ρ*‖H‖/(‖s‖*r)*weight r 0 1)+ρ*(2*‖H‖*weight r 0 1):=by
  let Y:=annularSelected A H s
  let Z:=annularSelected B H s
  have YA:=annular_selected_spec A H S
  have ZB:=annular_selected_spec B H S
  let G:=encode 0 1 r Z ZB.continuous
  have gcap:‖G‖≤2*‖H‖:=annular_solution_common_norm B S r0 b ZB
  have wle:∀x∈Ioc (0:ℝ) 1,weight r 0 x≤weight r 0 1:=fun x X=>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right X.2 _) r0.le)
  have GG:∀x∈Ioc (0:ℝ) 1,‖Z x‖≤2*‖H‖*weight r 0 1:=by
    intro x X
    have J:‖Z x/(weight r 0 x:ℂ)‖≤2*‖H‖:=(G.norm_coe_le_norm ⟨x,⟨X.1.le,X.2⟩⟩).trans gcap
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at J
    exact ((div_le_iff₀ (weight_pos ..)).mp J).trans (mul_le_mul_of_nonneg_left (wle x X) (by positivity))
  have HH:∀x∈Ioc (0:ℝ) 1,‖Y x-Z x‖≤4*ρ*‖H‖/(‖s‖*r)*weight r 0 1:=by
    intro x X
    exact (actual_annular_load_difference A B R D S r0 a b H ⟨X.1.le,X.2⟩).trans
      (mul_le_mul_of_nonneg_left (wle x X) (by positivity))
  have E:=inner_small (A.patch S.1) (show (1:ℝ)∈Ioc 0 1 by norm_num) HH
  have L:=inner_small ((differenceLoad A B ρ R D).patch S.1) (show (1:ℝ)∈Ioc 0 1 by norm_num) GG
  rw [threshold_weight_boundary,div_one,mul_one] at E L
  have dec:inner 0 1 (w 3 s) A.V Y 1-inner 0 1 (w 3 s) B.V Z 1=
      inner 0 1 (w 3 s) A.V (Y-Z) 1+inner 0 1 (w 3 s) (differenceLoad A B ρ R D).V Z 1:=by
    rw [show Y-Z=(fun x=>Y x-Z x) by rfl,(A.patch S.1).inner_sub YA.continuous ZB.continuous,
      show inner 0 1 (w 3 s) (differenceLoad A B ρ R D).V Z 1=
      inner 0 1 (w 3 s) A.V Z 1-inner 0 1 (w 3 s) B.V Z 1 from inner_load_difference A B R D S.1 true ZB.continuous 1]
    ring
  change ‖-inner 0 1 (w 3 s) A.V Y 1-(-inner 0 1 (w 3 s) B.V Z 1)‖≤_
  rw [show -inner 0 1 (w 3 s) A.V Y 1-(-inner 0 1 (w 3 s) B.V Z 1)=
    -(inner 0 1 (w 3 s) A.V Y 1-inner 0 1 (w 3 s) B.V Z 1) by ring,norm_neg,dec]
  exact (norm_add_le _ _).trans (add_le_add E L)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
