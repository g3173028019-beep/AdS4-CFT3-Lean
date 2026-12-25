import AdS4CFT3.ThermalHairHomogeneousCooperativePositivePair

/-! A positive ratio near a regular tip and zero Wronskian limit
suffice for the cooperative growing system, without a separate
positive Wronskian tip hypothesis. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem positive_cooperative_zero_normal_tip
    {R:ℝ} {x w a b:ℝ→ℝ}
    (X:∀r>R,HasDerivAt x (a r*w r) r) (W:∀r>R,HasDerivAt w (b r*x r) r)
    (ap:∀r>R,0<a r) (bp:∀r>R,0<b r)
    (tip0:∀ᶠ r in 𝓝[>]R,0<x r) (wt:Tendsto w (𝓝[>]R) (𝓝 0)):
    (∀r>R,0<x r∧0<w r)∧StrictMonoOn w (Ioi R):=by
  obtain ⟨a₀,ra,near⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp tip0
  have Wp:∀r∈Ioo R a₀,0<deriv w r:=by
    intro r hr
    rw [(W r hr.1).deriv]
    exact mul_pos (bp r hr.1) (near hr)
  have Ws:StrictMonoOn w (Ioo R a₀):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioo R a₀)
      (fun r hr=>(W r hr.1).continuousAt.continuousWithinAt)
    simpa only [interior_Ioo] using Wp
  have W0(r:ℝ)(hr:r∈Ioo R a₀):0≤w r:=by
    apply le_of_tendsto wt
    filter_upwards [Ioo_mem_nhdsGT hr.1] with q hq
    exact (Ws ⟨hq.1,hq.2.trans hr.2⟩ hr hq.2).le
  have tip:∀ᶠ r in 𝓝[>]R,0<x r∧0<w r:=by
    filter_upwards [Ioo_mem_nhdsGT ra] with r hr
    let t:=(R+r)/2
    have ht:t∈Ioo R a₀:=by constructor <;> dsimp [t] <;> linarith [hr.1,hr.2]
    have tr:t<r:=by dsimp [t];linarith [hr.1]
    exact ⟨near hr,(W0 t ht).trans_lt (Ws ht hr tr)⟩
  exact positive_cooperative_real_pair X W ap bp tip

#print axioms positive_cooperative_zero_normal_tip
end AdS4CFT3.Scalar.Thermal.Homogeneous
