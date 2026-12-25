import Mathlib

/-! Integrating the true Riccati derivative with the geometric UV metric-rate correction. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem real_BF_ratio_corrected_jet {r μ D y':ℝ} (rp:0<r) (mp:0<μ)
    {y:ℝ→ℝ} (Y:HasDerivAt y y' r):
    HasDerivAt (fun t=>y t-Real.log (t/μ)+D/t^2) (y'-r⁻¹-2*D/r^3) r:=by
  have L:HasDerivAt (fun t:ℝ=>Real.log (t/μ)) r⁻¹ r:=by
    apply ((Real.hasDerivAt_log (div_pos rp mp).ne').comp r ((hasDerivAt_id' r).div_const μ)).congr_deriv
    field_simp [rp.ne',mp.ne'] <;> ring
  have Q:HasDerivAt (fun t:ℝ=>D/t^2) (-2*D/r^3) r:=by
    apply ((hasDerivAt_const r D).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 rp.ne')).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [rp.ne'] <;> ring
  apply ((Y.sub L).add Q).congr_deriv
  ring
#print axioms real_BF_ratio_corrected_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
