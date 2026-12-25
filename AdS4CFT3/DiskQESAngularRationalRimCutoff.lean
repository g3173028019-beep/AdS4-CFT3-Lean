import AdS4CFT3.DiskQESAngularRegularPrimitiveRimQuadratic
import AdS4CFT3.DiskQESAngularVanishingPrimalRegularizerSequence

/-!
# A rational rim cutoff for strong physical-gradient reconstruction

For δ>0 the simple cutoff χδ=t/(t+δ) is zero at the
rim, bounded between zero and one, with χδ≤t/δ and
derivative δ/(t+δ)². The product tχδ′≤1 uniformly,
and for every actual positive depth χδ→1 and χδ′→0.
Multiplying a regular quadratic-rim primitive by
χδ gives a true cubic-rim trial, while the extra
weighted radial derivative term remains uniformly
bounded by its quadratic rim coefficient. No
artificial additional angular or axial boundary
condition is introduced.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def physicalRationalRimCut (δ t : ℝ):ℝ:=t/(t+δ)
def physicalRationalRimCutDerivative (δ t : ℝ):ℝ:=δ/(t+δ)^2

theorem rational_rim_cut_hasDerivAt {δ t : ℝ} (D : 0<δ) (T : 0≤t):
    HasDerivAt (physicalRationalRimCut δ) (physicalRationalRimCutDerivative δ t) t := by
  have A:= (hasDerivAt_id t).div ((hasDerivAt_id t).add_const δ) (show 0<t+δ by positivity).ne'
  apply A.congr_deriv
  unfold physicalRationalRimCutDerivative
  simp only [id_eq,mul_one,one_mul,add_sub_cancel_left]

theorem rational_rim_cut_bounds {δ t : ℝ} (D : 0<δ) (T : 0≤t):
    0≤physicalRationalRimCut δ t ∧ physicalRationalRimCut δ t≤1 ∧ physicalRationalRimCut δ t≤t/δ := by
  unfold physicalRationalRimCut
  exact ⟨div_nonneg T (by positivity),div_le_one (by positivity) |>.mpr (by linarith only [D]),
    div_le_div_of_nonneg_left T D (by linarith only [T])⟩

theorem rational_rim_cut_derivative_nonneg {δ t : ℝ} (D : 0<δ):
    0≤physicalRationalRimCutDerivative δ t:=div_nonneg D.le (sq_nonneg _)

theorem rational_rim_cut_derivative_scaled_bound {δ t : ℝ} (D : 0<δ) (T : 0≤t):
    t*physicalRationalRimCutDerivative δ t≤1 := by
  unfold physicalRationalRimCutDerivative
  rw [←mul_div_assoc]
  apply (div_le_one (sq_pos_of_pos (show 0<t+δ by positivity))).mpr
  nlinarith only [sq_nonneg t,sq_nonneg δ,mul_nonneg T D.le]

theorem actual_radial_weight_sqrt_upper {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    sqrt (radialWeight t)≤1/t := by
  unfold radialWeight
  rw [Real.sqrt_div (ang_pos T).le,sqrt_sq T.1.le]
  apply div_le_div_of_nonneg_right _ T.1.le
  exact (sqrt_le_sqrt (by unfold ang;linarith only [sq_nonneg t])).trans_eq sqrt_one

theorem rational_rim_cut_extra_weighted_gradient_bound {δ t m z : ℝ} (D : 0<δ)
    (T : t∈Ioo (0:ℝ) 1) (M : 0≤m) (H : |z|≤m*t^2):
    |sqrt (radialWeight t)*physicalRationalRimCutDerivative δ t*z|≤m := by
  have A:=actual_radial_weight_sqrt_upper T
  have B:=rational_rim_cut_derivative_scaled_bound D T.1.le
  have C:=rational_rim_cut_derivative_nonneg (t:=t) D
  rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg C]
  have W:=mul_le_mul (mul_le_mul_of_nonneg_right A C) H (abs_nonneg _) (mul_nonneg (div_nonneg zero_le_one T.1.le) C)
  have Q:(1/t*physicalRationalRimCutDerivative δ t)*(m*t^2)=m*(t*physicalRationalRimCutDerivative δ t):=by
    field_simp [T.1.ne']
  rw [Q] at W
  exact W.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left B M)

theorem rational_rim_cut_sequence_limit {t : ℝ} (T : 0<t):
    Tendsto (fun n=>physicalRationalRimCut (vanishingPrimalRegularizer n) t) atTop (𝓝 1) := by
  have A:Tendsto (fun n=>t+vanishingPrimalRegularizer n) atTop (𝓝 t):=by
    simpa only [add_zero] using vanishing_primal_regularizer_limit.const_add t
  have B:= (tendsto_const_nhds (x:=t)).div A T.ne'
  unfold physicalRationalRimCut
  change Tendsto ((fun _ : ℕ => t) / (fun n => t+vanishingPrimalRegularizer n)) atTop (𝓝 1)
  simpa only [div_self T.ne'] using B

theorem rational_rim_cut_derivative_sequence_limit {t : ℝ} (T : 0<t):
    Tendsto (fun n=>physicalRationalRimCutDerivative (vanishingPrimalRegularizer n) t) atTop (𝓝 0) := by
  have A:Tendsto (fun n=>t+vanishingPrimalRegularizer n) atTop (𝓝 t):=by
    simpa only [add_zero] using vanishing_primal_regularizer_limit.const_add t
  have B:=vanishing_primal_regularizer_limit.div (A.pow 2) (pow_ne_zero _ T.ne')
  unfold physicalRationalRimCutDerivative
  change Tendsto (vanishingPrimalRegularizer / (fun n => (t+vanishingPrimalRegularizer n)^2)) atTop (𝓝 0)
  simpa only [zero_div] using B

#print axioms rational_rim_cut_extra_weighted_gradient_bound
#print axioms rational_rim_cut_derivative_sequence_limit
end AdS4CFT3.DiskQES.Angular
