import AdS4CFT3.ThermalHairHomogeneousPositiveBFPair

/-! Focused continuation of the exact homogeneous physical proof. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

def homogeneousRealBFRatio (x w:ℝ→ℝ) (r:ℝ):ℝ:=x r/w r

theorem real_BF_ratio_jet {R n:ℝ} {s U x w:ℝ→ℝ}
    (H:RealBFPair R n s U x w) {r:ℝ} (hr:R<r)
    (rp:0<r) (sp:0<s r) (wp:0<w r):
    HasDerivAt (homogeneousRealBFRatio x w)
      (r/s r*(1-(n^2+U r)*(homogeneousRealBFRatio x w r)^2/r^2)) r:=by
  apply ((H.field r hr).fun_div (H.normal r hr) wp.ne').congr_deriv
  unfold homogeneousRealBFRatio
  field_simp [rp.ne',sp.ne',wp.ne'] <;> ring

theorem real_BF_ratio_upper_derivative
    {R n:ℝ} (Rp:0<R) {s U x w:ℝ→ℝ}
    (H:RealBFPair R n s U x w) (sp:∀r>R,0<s r)
    (positive:∀r>R,0<n^2+U r)
    (wp:∀r>R,0<w r):
    ∀r>R,deriv (homogeneousRealBFRatio x w) r≤r/s r:=by
  intro r hr
  rw [(real_BF_ratio_jet H hr (Rp.trans hr) (sp r hr) (wp r hr)).deriv]
  apply (mul_le_mul_of_nonneg_left (show 1-(n^2+U r)*(homogeneousRealBFRatio x w r)^2/r^2≤1 by
    exact sub_le_self _ (div_nonneg (mul_nonneg (positive r hr).le (sq_nonneg _)) (sq_nonneg r))) (div_nonneg (Rp.trans hr).le (sp r hr).le)).trans_eq
  ring

#print axioms real_BF_ratio_upper_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous
