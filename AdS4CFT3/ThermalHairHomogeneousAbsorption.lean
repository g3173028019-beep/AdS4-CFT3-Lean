import AdS4CFT3.ThermalHairHomogeneousPhysicalFluxEndpoints

/-!
# Actual homogeneous Dirichlet and Robin absorption

The normalization b_H=R of the true homogeneous scalar ingoing
solution gives a nonzero current on every nonzero real frequency,
with the BF scale held fixed. It forbids Dirichlet or real Robin
source-free solutions on that axis. For Re z>0, a nonzero imaginary
part is likewise excluded by the exact current monotonicity. These
are necessary spectral conditions, not a claim of purely real
growing-mode stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem homogeneous_normalized_nonzero {R:ℝ} {s τ:ℝ→ℝ} {z:ℂ}
    {ψ η b c:ℝ→ℂ} {bH cH:ℂ}
    (T:HomogeneousAdvancedTrace R s τ z ψ η b c bH cH) (nh:bH≠0):
    ∃r>R,ψ r≠0:=by
  by_contra! no
  have E:∀ᶠ r:ℝ in 𝓝[>]R,b r=0:=by
    filter_upwards [self_mem_nhdsWithin,T.field] with r hr e
    have h:=no r hr
    rw [e] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
  have L:Tendsto b (𝓝[>]R) (𝓝 0):=
    tendsto_const_nhds.congr' (E.mono (fun _ h=>h.symm))
  exact nh (tendsto_nhds_unique T.size L)

theorem homogeneous_ingoing_axis_BF_absorption
    {R μ:ℝ} (mp:0<μ) {s U τ:ℝ→ℝ} {z:ℂ}
    (sp:∀r>R,0<s r) (st:Tendsto s (𝓝[>]R) (𝓝 0))
    (S:Tendsto (fun r=>s r/r^2) atTop (𝓝 1))
    {ψ η b c:ℝ→ℂ} {α β bH cH:ℂ}
    (H:RealOpticalMasterRows R z s U ψ η)
    (BF:HomogeneousBFTrace μ s ψ η α β)
    (T:HomogeneousAdvancedTrace R s τ z ψ η b c bH cH)
    (iz:z.re=0):
    (conj β*α).im=z.im*Complex.normSq bH:=by
  have C:=homogeneous_imaginary_axis_current_conserved H (fun r hr=>(sp r hr).ne') iz
  have hr:R<R+1:=lt_add_one _
  have tip:=homogeneous_axis_tip_current T st iz
  have uv:=homogeneous_strong_BF_UV_current mp S
    ((eventually_gt_atTop R).mono (fun r hr=>(sp r hr).ne')) BF
  have ir:Tendsto (homogeneousCurrent ψ η) (𝓝[>]R) (𝓝 (homogeneousCurrent ψ η (R+1))):=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r rp
      exact C _ hr r rp)
  have ur:Tendsto (homogeneousCurrent ψ η) atTop (𝓝 (homogeneousCurrent ψ η (R+1))):=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop R] with r rp
      exact C _ hr r rp)
  exact (tendsto_nhds_unique uv ur).trans (tendsto_nhds_unique ir tip)

theorem BF_absorption_excludes_real_axis_source_zeros
    {z α β bH:ℂ} (zi:z.im≠0) (hp:bH≠0)
    (A:(conj β*α).im=z.im*Complex.normSq bH):
    α≠0∧∀κ:ℝ,(κ:ℂ)*α-β≠0:=by
  have neq:z.im*Complex.normSq bH≠0:=
    mul_ne_zero zi (fun h=>hp (Complex.normSq_eq_zero.mp h))
  constructor
  · intro e
    apply neq
    rw [←A,e,mul_zero,Complex.zero_im]
  · intro κ h
    have e:β=(κ:ℂ)*α:=(sub_eq_zero.mp h).symm
    apply neq
    rw [←A,e]
    simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
    ring

theorem BF_absorption_normalized_response_sign
    {z α β bH:ℂ} (an:α≠0)
    (A:(conj β*α).im=z.im*Complex.normSq bH):
    (β/α).im= -z.im*Complex.normSq bH/Complex.normSq α:=by
  rw [Complex.div_im,←sub_div,show -z.im*Complex.normSq bH=-(z.im*Complex.normSq bH) by ring,←A]
  congr 1
  simp [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem BF_absorption_robin_response_sign
    {z α β bH:ℂ} (κ:ℝ) (an:(κ:ℂ)*α-β≠0)
    (A:(conj β*α).im=z.im*Complex.normSq bH):
    (α/((κ:ℂ)*α-β)).im= -z.im*Complex.normSq bH/Complex.normSq ((κ:ℂ)*α-β):=by
  rw [Complex.div_im,←sub_div,show -z.im*Complex.normSq bH=-(z.im*Complex.normSq bH) by ring,←A]
  congr 1
  simp [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem homogeneous_offaxis_excludes_source_zeros
    {R μ:ℝ} (mp:0<μ) {s U τ:ℝ→ℝ} {z:ℂ}
    (sp:∀r>R,0<s r) (st:Tendsto s (𝓝[>]R) (𝓝 0))
    (S:Tendsto (fun r=>s r/r^2) atTop (𝓝 1)) (opt:Tendsto τ (𝓝[>]R) atBot)
    {ψ η b c:ℝ→ℂ} {α β bH cH:ℂ}
    (H:RealOpticalMasterRows R z s U ψ η)
    (BF:HomogeneousBFTrace μ s ψ η α β)
    (T:HomogeneousAdvancedTrace R s τ z ψ η b c bH cH)
    (zp:0<z.re) (zi:z.im≠0) (nh:bH≠0):
    α≠0∧∀κ:ℝ,(κ:ℂ)*α-β≠0:=by
  have J:=homogeneous_strong_BF_UV_current mp S
    ((eventually_gt_atTop R).mono (fun r hr=>(sp r hr).ne')) BF
  have K:=homogeneous_growing_tip_current T st opt zp
  have zn:(z^2).im≠0:=by
    rw [pow_two,Complex.mul_im,show z.re*z.im+z.im*z.re=2*z.re*z.im by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) zp.ne') zi
  have exclusion:(conj β*α).im≠0:=by
    intro e
    rw [e] at J
    obtain ⟨r,hr,ne⟩:=homogeneous_normalized_nonzero T nh
    exact ne (homogeneous_offaxis_zero_current_exclusion H sp zn K J r hr).1
  constructor
  · intro e
    apply exclusion
    rw [e,mul_zero,Complex.zero_im]
  · intro κ h
    have e:β=(κ:ℂ)*α:=(sub_eq_zero.mp h).symm
    apply exclusion
    rw [e]
    simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
    ring

#print axioms homogeneous_ingoing_axis_BF_absorption
#print axioms homogeneous_offaxis_excludes_source_zeros
#print axioms BF_absorption_normalized_response_sign
end AdS4CFT3.Scalar.Thermal.Homogeneous
