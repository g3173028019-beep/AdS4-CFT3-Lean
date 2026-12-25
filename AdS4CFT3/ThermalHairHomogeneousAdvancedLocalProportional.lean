import AdS4CFT3.ThermalHairHomogeneousAdvancedBilinearWronskian

/-! Focused continuation of the exact homogeneous physical proof. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem homogeneous_regular_advanced_proportional_near_tip
    {R:ℝ} {s U τ:ℝ→ℝ} {z:ℂ} {ψ η φ χ b c B C:ℝ→ℂ} {bH cH BH CH:ℂ}
    (F:RealOpticalMasterRows R z s U ψ η) (G:RealOpticalMasterRows R z s U φ χ)
    (sp:∀r>R,s r≠0)
    (A:HomogeneousAdvancedTrace R s τ z ψ η b c bH cH)
    (T:HomogeneousAdvancedTrace R s τ z φ χ B C BH CH)
    (Bn:BH≠0) (st:Tendsto s (𝓝[>]R) (𝓝 0)) (opt:Tendsto τ (𝓝[>]R) atBot) (zp:0≤z.re):
    ∃a:ℝ,R<a∧∀r∈Ioo R a,ψ r=(bH/BH)*φ r∧η r=(bH/BH)*χ r:=by
  have near:∀ᶠ r in 𝓝[>]R,φ r≠0:=by
    filter_upwards [T.field,T.size.eventually_ne Bn] with r e ne
    rw [e]
    exact mul_ne_zero (Complex.exp_ne_zero _) ne
  obtain ⟨a,ra,H⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp near
  let y:=fun r=>ψ r/φ r
  have W:=same_frequency_regular_advanced_Wronskian_zero F G A T st opt zp
  have J(r:ℝ)(hr:r∈Ioo R a):HasDerivAt y 0 r:=by
    apply ((F.field r hr.1).fun_div (G.field r hr.1) (H hr)).congr_deriv
    have d:η r*φ r=ψ r*χ r:=(sub_eq_zero.mp (W r hr.1)).symm
    calc
      _ = (η r*φ r-ψ r*χ r)/(s r:ℂ)/(φ r)^2:=by ring
      _ = 0:=by rw [d,sub_self,zero_div,zero_div]
  obtain ⟨k,hk⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr=>(J r hr).differentiableAt.differentiableWithinAt) (fun r hr=>(J r hr).deriv)
  have K:Tendsto y (𝓝[>]R) (𝓝 k):=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT ra] with r hr
      exact (hk r hr).symm)
  have L:Tendsto y (𝓝[>]R) (𝓝 (bH/BH)):=by
    apply (A.size.div T.size Bn).congr'
    filter_upwards [A.field,T.field,T.size.eventually_ne Bn] with r e1 e2 ne
    change b r/B r=ψ r/φ r
    rw [e1,e2]
    field_simp [ne,Complex.exp_ne_zero _] <;> ring
  have k0:=tendsto_nhds_unique K L
  refine ⟨a,ra,?_⟩
  intro r hr
  have q:y r=bH/BH:=(hk r hr).trans k0
  have m:ψ r=(bH/BH)*φ r:=(div_eq_iff (H hr)).mp q
  have d:=sub_eq_zero.mp (W r hr.1)
  unfold homogeneousBilinearWronskian at d
  have e:η r=(bH/BH)*χ r:=by
    apply (mul_right_cancel₀ (H hr))
    rw [←d,m]
    ring
  exact ⟨m,e⟩

#print axioms homogeneous_regular_advanced_proportional_near_tip
end AdS4CFT3.Scalar.Thermal.Homogeneous
