import AdS4CFT3.HydroElectricRNDyonicTensorMembraneFlow
import AdS4CFT3.HydroElectricRNDyonicTensorHydroUniform
/-!
# Quantitative complex DC horizon-flux transport at finite radius

The Riccati variable itself is a ratio of two zeros at z=0. Work instead
with Π/z at z≠0. Its radial derivative is r²H′; the global Jost bound is
integrable on every fixed physical slab and is O(|z|). Starting from the
true horizon value, this transports −h² to every fixed cutoff with an
explicit error uniform on the slab. Unlike setting z=0 in a divided
differential equation this proves a property of actual finite-frequency
waves approaching DC from complex causal directions.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open UV

theorem momentum_DC_error {h n b r R:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ}
    (causal:z.re≤0) (nz:z≠0) (size:‖z‖≤R) (hr:h<r):
    ‖flux h n b z (incoming hp hot z) r/z+(h:ℂ)^2‖≤
      (2/coercivity h n b*‖z‖*globalCap h n b R)*(r-h):=by
  let H:=incoming hp hot z;let F:=fun u:ℝ=>flux h n b z H u/z
  let K:=2/coercivity h n b*‖z‖*globalCap h n b R
  obtain ⟨E,I,S,_⟩:=incoming_spec hp hot causal
  have d {a:ℝ} (ha:h<a):HasDerivAt F ((a:ℂ)^2*deriv H a) a:=by
    apply ((flux_deriv hp ha S).div_const z).congr_deriv;dsimp only [H];field_simp [nz]
  have slope {a:ℝ} (ha:h<a):‖(a:ℂ)^2*deriv H a‖≤K:=by
    have A:=global_slope_control hp hot causal E ha (show 0≤globalCap h n b R from (Real.exp_pos _).le)
      (fun u U=>compact_bound hp hot causal E size U.1)
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp.trans ha)]
    rw [mul_comm];exact (le_div_iff₀ (sq_pos_of_pos (hp.trans ha))).mp A
  have tip:Tendsto F (𝓝[>]h) (𝓝 (-(h:ℂ)^2)):=by
    have J:=(horizon_flux (n:=n) (b:=b) hp z I).div_const z
    rw [E.horizon,mul_one,show -(h:ℂ)^2*z/z= -(h:ℂ)^2 by field_simp [nz]] at J;exact J
  have right:Tendsto (fun a:ℝ=>a) (𝓝[>]h) (𝓝 h):=tendsto_id.mono_left nhdsWithin_le_nhds
  have l:‖F r-(-(h:ℂ)^2)‖≤K*(r-h):=by
    apply le_of_tendsto_of_tendsto ((tip.const_sub (F r)).norm) ((right.const_sub r).const_mul K)
    filter_upwards [Ioo_mem_nhdsGT hr] with a ha
    have b:=integral_comparison (F:=F) (d:=fun u:ℝ=>(u:ℂ)^2*deriv H u) (M:=K) (e:=0)
      (hp.trans ha.1) ha.2.le (by norm_num) (fun u U=>d (ha.1.trans_le U.1))
      (fun u U=>by simpa only [Real.rpow_zero,mul_one] using slope (ha.1.trans_le U.1))
    simpa only [zero_add,Real.rpow_one,div_one] using b
  simpa only [sub_neg_eq_add] using l

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
