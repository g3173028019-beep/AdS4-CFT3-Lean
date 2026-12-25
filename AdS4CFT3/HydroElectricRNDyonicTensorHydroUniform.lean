import AdS4CFT3.HydroElectricRNDyonicTensorLowFrequencyKernel
import AdS4CFT3.HydroElectricRNDyonicTensorVolterraTail
/-!
# Low-frequency continuity through the horizon and the infinite UV cutoff

The Jost solution with H(h)=1 remains within O(|z|) of the static mode
on the *whole* hot exterior. The coefficient is explicit in radius and
total dyonic charge. This permits the physical DC and infinite-radius
limits to be coupled without assuming their interchange, including
approach along the real-frequency axis. No analyticity at z=0 is used.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open AdS4CFT3.Scalar.Thermal UV

def widthCost (h n b:ℝ):ℝ:=2/coercivity h n b/h
theorem cost_positive {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):0<widthCost h n b:=
  div_pos (div_pos (by norm_num) (coercive hp hot)) hp

theorem tip_excursion {h n b x B:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (E:seed h n b z H) (hx:h≤x) (pos:0≤B)
    (bound:∀u∈Icc h x,‖H u‖≤B):‖H x-1‖≤widthCost h n b*‖z‖*B:=by
  by_cases eq:h=x
  · subst x;rw [E.horizon,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (cost_positive hp hot).le (norm_nonneg _)) pos
  have inside:h<x:=lt_of_le_of_ne hx eq
  let K:=2/coercivity h n b*‖z‖*B
  have k0:0≤K:=mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (coercive hp hot).le) (norm_nonneg _)) pos
  have d:=E.master (jost_background hp hot) (show 0≤(-z).re by simpa using neg_nonneg.mpr causal)
  have a0:Tendsto (fun r:ℝ=>r) (𝓝[>]h) (𝓝 h):=tendsto_id.mono_left nhdsWithin_le_nhds
  have tip:Tendsto H (𝓝[>]h) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have L:=((tip.sub_const 1).norm).add (tendsto_const_nhds.div a0 hp.ne' : Tendsto (fun r:ℝ=>K/r) (𝓝[>]h) (𝓝 (K/h)))
  simp only [sub_self,norm_zero,zero_add] at L
  have result:‖H x-1‖≤K/h:=by
    apply ge_of_tendsto L
    filter_upwards [Ioo_mem_nhdsGT inside] with a limits
    obtain ⟨ha,ax⟩:=limits
    have ap:=hp.trans ha
    exact field_cap (H:=fun t=>H t-1) (D:=deriv H) ap ax.le k0
      (fun t T=>((d.field t (ha.trans_le T.1)).hasDerivAt.sub_const 1))
      (fun t T=>global_slope_control hp hot causal E (ha.trans_le T.1) pos
        (fun u U=>bound u ⟨U.1,U.2.trans T.2⟩))
  exact result.trans_eq (by dsimp [K,widthCost];ring)

theorem all_radius_small {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (E:seed h n b z H) (small:widthCost h n b*‖z‖≤1/2):
    ∀x:ℝ,h≤x→‖H x-1‖≤2*widthCost h n b*‖z‖:=by
  intro x hx
  obtain ⟨y,Y,max⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx) E.continuous.norm.continuousOn
  let M:=‖H y‖
  have cap:∀u∈Icc h x,‖H u‖≤M:=fun u U=>max U
  have out:=tip_excursion hp hot causal E Y.1 (norm_nonneg (H y)) (fun u U=>cap u ⟨U.1,U.2.trans Y.2⟩)
  have t:M≤‖H y-1‖+1:=by simpa only [sub_add_cancel,norm_one] using norm_add_le (H y-1) 1
  have M0:0≤M:=norm_nonneg _
  have two:M≤2:=by
    change ‖H y‖≤2;dsimp only [M] at t M0
    nlinarith only [t,out,mul_nonneg M0 (sub_nonneg.mpr small)]
  have r:=tip_excursion hp hot causal E hx (show (0:ℝ)≤2 by norm_num) (fun u U=>(cap u U).trans two)
  exact r.trans_eq (by ring)

theorem uniform_source {h n b:ℝ} {z s:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (E:seed h n b z H) (L:Tendsto H atTop (𝓝 s)) (small:widthCost h n b*‖z‖≤1/2):
    ‖s-1‖≤2*widthCost h n b*‖z‖:=by
  apply le_of_tendsto ((L.sub_const 1).norm)
  exact (eventually_ge_atTop h).mono (all_radius_small hp hot causal E small)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
