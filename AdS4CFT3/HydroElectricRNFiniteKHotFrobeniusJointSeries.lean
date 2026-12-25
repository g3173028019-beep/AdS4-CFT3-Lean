import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusJointParameters
import Mathlib.Analysis.Normed.Group.FunctionSeries
/-!
# Continuous actual horizon fields on the joint parameter/radial domain
The exact recurrence's joint coefficient continuity and
the common geometric majorant permit continuousOn_tsum
for the field and both derivative sums. Consequently the
true horizon seed and all its radial values vary
continuously in simultaneous K,c,s changes on the
whole crossing-disk cap. This is what is needed for
the small-momentum contour source expansion.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

lemma frob_joint_coeff_extended_continuous {a cap:ℝ} (hot:a<3) (H:ℂ) (n:ℕ):
    ContinuousOn (fun z:FrobParameter × ℂ=>frobCoeff a z.1.1 z.1.2.1 z.1.2.2 H n)
      (frobJointFieldDomain a cap):=
  (frob_coeff_joint_continuous hot H n).comp continuous_fst.continuousOn
    (fun z Z=>Z.1)

theorem frob_joint_field_continuous {a cap:ℝ} (hot:a<3) (H:ℂ):
    ContinuousOn (fun z:FrobParameter × ℂ=>frobField a z.1.1 z.1.2.1 z.1.2.2 H z.2)
      (frobJointFieldDomain a cap):=by
  unfold frobField
  apply continuousOn_tsum (u:=fun n=>2*‖H‖*(1/2:ℝ)^n)
  · intro n
    exact (frob_joint_coeff_extended_continuous hot H n).mul ((continuous_snd.pow n).continuousOn)
  · exact (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)).mul_left _
  · intro n z Z
    exact frob_joint_term_bound hot H Z.1 Z.2 n

theorem frob_joint_first_continuous {a cap:ℝ} (hot:a<3) (H:ℂ):
    ContinuousOn (fun z:FrobParameter × ℂ=>frobFirst a z.1.1 z.1.2.1 z.1.2.2 H z.2)
      (frobJointFieldDomain a cap):=by
  unfold frobFirst
  apply continuousOn_tsum (u:=fun n=>2*‖H‖*cap*(1/2:ℝ)^n)
  · intro n
    exact ((frob_joint_coeff_extended_continuous hot H (n+1)).const_mul
      ((n+1:ℕ):ℂ)).mul ((continuous_snd.pow n).continuousOn)
  · exact (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)).mul_left _
  · intro n z Z
    exact frob_joint_first_term_bound hot H Z.1 Z.2 n

theorem frob_joint_second_continuous {a cap:ℝ} (hot:a<3) (H:ℂ):
    ContinuousOn (fun z:FrobParameter × ℂ=>frobSecond a z.1.1 z.1.2.1 z.1.2.2 H z.2)
      (frobJointFieldDomain a cap):=by
  unfold frobSecond
  apply continuousOn_tsum (u:=fun n=>2*‖H‖*cap^2*(1/2:ℝ)^n)
  · intro n
    exact ((frob_joint_coeff_extended_continuous hot H (n+2)).const_mul
      (((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ))).mul ((continuous_snd.pow n).continuousOn)
  · exact (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)).mul_left _
  · intro n z Z
    exact frob_joint_second_term_bound hot H Z.1 Z.2 n

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
