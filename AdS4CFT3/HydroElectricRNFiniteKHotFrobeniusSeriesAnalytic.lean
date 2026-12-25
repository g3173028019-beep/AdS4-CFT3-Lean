import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSeriesBounds
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHolomorphic
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-!
# Genuine joint-domain analytic horizon field and slope
The explicit majorant makes the field and slope/second
radial series locally uniformly convergent in the complex
frequency disk |s|<κ/4. Each term is holomorphic there,
so the actual sums are holomorphic in s. The same field
and differentiated series are holomorphic in x on the
complex horizon-radius disk. This gives the analytic
objects needed for termwise ODE matching.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

theorem frob_field_parameter_holomorphic {a K c:ℝ} (hot:a<3) {H x:ℂ}
    (X:‖x‖≤frobRadius a K c):
    DifferentiableOn ℂ (fun s=>frobField a K c s H x) (frobOpenDisk a):=by
  unfold frobField
  apply Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 0)
  · intro n
    exact (frob_coeff_holomorphic hot H n).mul_const (x^n)
  · exact frobOpenDisk_isOpen a
  · intro n s S
    exact frob_term_bound hot (frobDisk_mem_of_norm_lt S) X n

theorem frob_first_parameter_holomorphic {a K c:ℝ} (hot:a<3) {H x:ℂ}
    (X:‖x‖≤frobRadius a K c):
    DifferentiableOn ℂ (fun s=>frobFirst a K c s H x) (frobOpenDisk a):=by
  unfold frobFirst
  apply Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 1)
  · intro n
    exact ((frob_coeff_holomorphic hot H (n+1)).const_mul ((n+1:ℕ):ℂ)).mul_const (x^n)
  · exact frobOpenDisk_isOpen a
  · intro n s S
    exact frob_first_term_bound hot (frobDisk_mem_of_norm_lt S) X n

theorem frob_second_parameter_holomorphic {a K c:ℝ} (hot:a<3) {H x:ℂ}
    (X:‖x‖≤frobRadius a K c):
    DifferentiableOn ℂ (fun s=>frobSecond a K c s H x) (frobOpenDisk a):=by
  unfold frobSecond
  apply Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 2)
  · intro n
    exact ((frob_coeff_holomorphic hot H (n+2)).const_mul
      (((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ))).mul_const (x^n)
  · exact frobOpenDisk_isOpen a
  · intro n s S
    exact frob_second_term_bound hot (frobDisk_mem_of_norm_lt S) X n

lemma frob_radial_ball_norm {a K c:ℝ} {x:ℂ} (X:x∈ball (0:ℂ) (frobRadius a K c)):
    ‖x‖≤frobRadius a K c:=by
  have H:‖x‖<frobRadius a K c:=by simpa only [mem_ball,dist_zero_right] using X
  exact H.le

lemma frob_term_radial_holomorphic (a K c:ℝ) (s H:ℂ) (n:ℕ):
    Differentiable ℂ (fun x=>frobTerm a K c s H x n):=
  (differentiable_id.pow n).const_mul _

lemma frob_first_term_radial_holomorphic (a K c:ℝ) (s H:ℂ) (n:ℕ):
    Differentiable ℂ (fun x=>frobFirstTerm a K c s H x n):=
  (differentiable_id.pow n).const_mul _

theorem frob_field_radial_holomorphic {a K c:ℝ} (hot:a<3) {s H:ℂ} (S:s∈frobDisk a):
    DifferentiableOn ℂ (frobField a K c s H) (ball (0:ℂ) (frobRadius a K c)):=by
  unfold frobField
  apply Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 0)
  · exact fun n=>(frob_term_radial_holomorphic a K c s H n).differentiableOn
  · exact isOpen_ball
  · exact fun n x X=>frob_term_bound hot S (frob_radial_ball_norm X) n

theorem frob_first_radial_holomorphic {a K c:ℝ} (hot:a<3) {s H:ℂ} (S:s∈frobDisk a):
    DifferentiableOn ℂ (frobFirst a K c s H) (ball (0:ℂ) (frobRadius a K c)):=by
  unfold frobFirst
  apply Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 1)
  · exact fun n=>(frob_first_term_radial_holomorphic a K c s H n).differentiableOn
  · exact isOpen_ball
  · exact fun n x X=>frob_first_term_bound hot S (frob_radial_ball_norm X) n

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
