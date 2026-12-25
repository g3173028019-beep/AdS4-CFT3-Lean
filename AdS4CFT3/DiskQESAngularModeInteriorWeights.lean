import AdS4CFT3.DiskQESAngularModeUniformUVEstimate

/-!
# Uniform physical Jacobi coefficient bounds on a compact disk subchart

The physical radial/angle weights have singular endpoints,
so interior derivative estimates must distinguish compact
subcharts from the full disk. On b≤t≤d with 0<b≤d<1,
p has a positive lower bound 1−d² and upper bound 1/b²;
w≤1/[b²(1−d²)] and |p'|≤2/b³. These explicit
frequency-independent constants are used to control actual
Green derivatives in the high angular-frequency limit.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Renyi.Disk

theorem interior_weight_bounds {b d t : ℝ} (B : 0<b) (D : d<1) (T : t∈Icc b d):
    0<1-d^2 ∧ 1-d^2≤radialWeight t ∧ radialWeight t≤1/b^2 ∧
      angularWeight t≤1/(b^2*(1-d^2)) := by
  have T0:0<t:=B.trans_le T.1
  have T1:t<1:=T.2.trans_lt D
  have D0:0≤d:=T0.le.trans T.2
  have Dp:0<1-d^2:=gap D0 D
  have Tp:0<1-t^2:=gap T0.le T1
  have A:t^2≤d^2:=pow_le_pow_left₀ T0.le T.2 _
  have F:b^2≤t^2:=pow_le_pow_left₀ B.le T.1 _
  have E:t^2≤1:=pow_le_one₀ T0.le T1.le
  refine ⟨Dp,?_,?_,?_⟩
  · unfold radialWeight ang
    apply (le_div_iff₀ (sq_pos_of_pos T0)).mpr
    have H:=mul_le_mul_of_nonneg_left E Dp.le
    nlinarith only [H,A]
  · unfold radialWeight ang
    have L:(1-t^2)/t^2≤1/t^2:=div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg t]) (sq_nonneg t)
    exact L.trans (one_div_le_one_div_of_le (sq_pos_of_pos B) F)
  · unfold angularWeight ang
    apply one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos B) Dp)
    exact mul_le_mul F (by linarith only [A]) Dp.le (sq_nonneg t)

theorem interior_radial_weight_deriv_bound {b d t : ℝ} (B : 0<b) (D : d<1) (T : t∈Icc b d):
    |deriv radialWeight t|≤2/b^3 := by
  have X:t∈Ioo (0:ℝ) 1:=⟨B.trans_le T.1,T.2.trans_lt D⟩
  have E:=jacobi_radial_weight_d X
  change HasDerivAt radialWeight (-2/t^3) t at E
  rw [E.deriv,abs_div,abs_neg,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_of_nonneg (pow_nonneg X.1.le _)]
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos B _) (pow_le_pow_left₀ B.le T.1 _)

#print axioms interior_weight_bounds
#print axioms interior_radial_weight_deriv_bound
end AdS4CFT3.DiskQES.Angular
