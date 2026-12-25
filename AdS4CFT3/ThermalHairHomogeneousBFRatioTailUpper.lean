import AdS4CFT3.ThermalHairHomogeneousBFRatioTailJet

/-! Integrating the true Riccati derivative with the geometric UV metric-rate correction. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem real_BF_ratio_tail_upper
    {a μ D:ℝ} (ap:0<a) (mp:0<μ) (Dp:0≤D)
    {y:ℝ→ℝ} (Y:∀r≥a,DifferentiableAt ℝ y r)
    (DY:∀r≥a,deriv y r≤1/r+2*D/r^3)
    {χ:ℝ} (uv:Tendsto (fun r=>y r-Real.log (r/μ)) atTop (𝓝 χ)):
    ∀r≥a,χ≤y r-Real.log (r/μ)+D/r^2:=by
  let f:=fun r=>y r-Real.log (r/μ)+D/r^2
  have J(r:ℝ)(hr:a≤r):HasDerivAt f (deriv y r-r⁻¹-2*D/r^3) r:=
    real_BF_ratio_corrected_jet (ap.trans_le hr) mp (Y r hr).hasDerivAt
  have anti:AntitoneOn f (Ici a):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a) (fun r hr=>(J r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (J r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(J r hr.le).deriv]
      have e:=DY r hr.le
      rw [one_div] at e
      linarith
  have tail:Tendsto (fun r:ℝ=>D/r^2) atTop (𝓝 0):=by
    have Q: Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
    apply (show Tendsto (fun r:ℝ=>D*(r⁻¹)^2) atTop (𝓝 0)
      by simpa only [zero_pow (by norm_num : 2≠0),mul_zero] using (Q.pow 2).const_mul D).congr'
    filter_upwards with r
    ring
  have F:Tendsto f atTop (𝓝 χ):=by simpa only [f,add_zero] using uv.add tail
  intro r hr
  apply le_of_tendsto F
  filter_upwards [eventually_gt_atTop r] with q rq
  exact anti hr (hr.trans rq.le) rq.le

#print axioms real_BF_ratio_tail_upper
end AdS4CFT3.Scalar.Thermal.Homogeneous
