import AdS4CFT3.ThermalHairHomogeneousStaticCrossWronskian
import AdS4CFT3.ThermalHairHomogeneousStrongBFSubtraction

/-!
# True BF logarithmic cross-pair and uniform growth bound for static counterterms

For two actual strong BF pairs (X,N), (Y,M), the
renormalized mixed expression Y(N−X/L) tends to
−β_bg α_var, where L=log(r/μ). This follows from the exact
strong normal condition, not merely a leading-order field
expansion. The auxiliary bound |X|,|N|,|Y|≤C√r is
sufficient to remove the real blackening curvature-rate
drift of O(r^-2). In particular arbitrary nonzero
background and perturbation logarithmic sources are allowed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem static_BF_log_real_diverges {μ:ℝ} (mp:0<μ):
    Tendsto (fun r:ℝ=>Real.log (r/μ)) atTop atTop:=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)

theorem static_BF_log_eventually_nonzero {μ:ℝ} (mp:0<μ):
    ∀ᶠ r in atTop,dynBFLog μ r≠0:=by
  filter_upwards [(static_BF_log_real_diverges mp).eventually (eventually_gt_atTop 0)] with r h
  exact Complex.ofReal_ne_zero.mpr h.ne'

theorem static_BF_log_inverse_zero {μ:ℝ} (mp:0<μ):
    Tendsto (fun r=> (dynBFLog μ r)⁻¹) atTop (𝓝 0):=by
  have L:=(tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (static_BF_log_real_diverges mp)
  change Tendsto (fun r:ℝ=> (↑(Real.log (r/μ)):ℂ)⁻¹) atTop (𝓝 0)
  simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp L

theorem static_BF_value_over_log_limit {μ:ℝ} (mp:0<μ) {s:ℝ→ℝ}
    {ψ η:ℝ→ℂ} {α β:ℂ} (BF:HomogeneousBFTrace μ s ψ η α β):
    Tendsto (fun r=>homogeneousBFValue ψ r/dynBFLog μ r) atTop (𝓝 α):=by
  have L:=static_BF_log_inverse_zero mp
  have T: Tendsto (fun r=>(homogeneousBFValue ψ r-dynBFLog μ r*α)*(dynBFLog μ r)⁻¹+α)
      atTop (𝓝 α):=by
    simpa only [mul_zero,zero_add] using (BF.response.mul L).add_const α
  apply T.congr'
  filter_upwards [static_BF_log_eventually_nonzero mp] with r h
  field_simp [h] <;> ring

theorem static_BF_counterterm_pair_limit {μ:ℝ} (mp:0<μ) {s:ℝ→ℝ}
    {ψ η ψ' η':ℝ→ℂ} {α β A B:ℂ}
    (Bg:HomogeneousBFTrace μ s ψ η α β) (Var:HomogeneousBFTrace μ s ψ' η' A B):
    Tendsto (fun r=>homogeneousBFValue ψ' r*
      (homogeneousBFNormal s ψ η r-homogeneousBFValue ψ r/dynBFLog μ r))
      atTop (𝓝 (-β*A)):=by
  have Y:=static_BF_value_over_log_limit mp Var
  have G:=physical_BF_log_subtracted_normal_limit Bg
  have Z:Tendsto (fun r=>dynBFLog μ r*homogeneousBFNormal s ψ η r-homogeneousBFValue ψ r)
      atTop (𝓝 (-β)):=by
    apply G.neg.congr'
    filter_upwards with r
    ring
  apply (Z.mul Y).congr'
  filter_upwards [static_BF_log_eventually_nonzero mp] with r h
  change (dynBFLog μ r*homogeneousBFNormal s ψ η r-homogeneousBFValue ψ r)*
    (homogeneousBFValue ψ' r/dynBFLog μ r)=_
  field_simp [h] <;> ring

theorem static_strong_BF_value_sqrt_bound {μ:ℝ} (mp:0<μ) {s:ℝ→ℝ}
    {ψ η:ℝ→ℂ} {α β:ℂ} (H:HomogeneousBFTrace μ s ψ η α β):
    ∃C a:ℝ,0≤C∧1<a∧∀r≥a,
      ‖homogeneousBFValue ψ r‖≤C*Real.sqrt r∧‖homogeneousBFNormal s ψ η r‖≤C:=by
  obtain ⟨M,Mp,MB0⟩:=finite_endpoint_bound H.response.norm
  obtain ⟨N,Np,NB0⟩:=finite_endpoint_bound (actual_homogeneous_BF_normal_limit mp H).norm
  have MB:∀ᶠ r in atTop,‖homogeneousBFValue ψ r-dynBFLog μ r*α‖≤M:=
    MB0.mono (fun r h=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h)
  have NB:∀ᶠ r in atTop,‖homogeneousBFNormal s ψ η r‖≤N:=
    NB0.mono (fun r h=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h)
  obtain ⟨a,A⟩:=eventually_atTop.mp (((MB.and NB).and (actual_BF_log_sqrt_bound mp)).and (eventually_gt_atTop (1:ℝ)))
  let C:=max (M+‖α‖) N
  have Cp:0≤C:=(add_nonneg Mp (norm_nonneg _)).trans (le_max_left _ _)
  refine ⟨C,a,Cp,(A a le_rfl).2,?_⟩
  intro r hr
  obtain ⟨⟨⟨mb,nb⟩,lb⟩,r1⟩:=A r hr
  have s1:1≤Real.sqrt r:=Real.one_le_sqrt.mpr r1.le
  refine ⟨?_,nb.trans (le_max_right _ _)⟩
  calc
    _ = ‖(homogeneousBFValue ψ r-dynBFLog μ r*α)+dynBFLog μ r*α‖:=by congr 1;ring
    _ ≤ ‖homogeneousBFValue ψ r-dynBFLog μ r*α‖+‖dynBFLog μ r*α‖:=norm_add_le _ _
    _ ≤ M+Real.sqrt r*‖α‖:=by rw [norm_mul];exact add_le_add mb (mul_le_mul_of_nonneg_right lb (norm_nonneg _))
    _ ≤ Real.sqrt r*M+Real.sqrt r*‖α‖:=by
      exact add_le_add (by nlinarith [mul_nonneg Mp (sub_nonneg.mpr s1)]) le_rfl
    _ = (M+‖α‖)*Real.sqrt r:=by ring
    _ ≤ C*Real.sqrt r:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

#print axioms static_BF_counterterm_pair_limit
#print axioms static_strong_BF_value_sqrt_bound
end AdS4CFT3.Scalar.Thermal.Homogeneous
