import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusLocalPhysical
/-!
# Third derivative of the actual normal horizon branch
In the full nonresonant complex frequency disk, the
already convergent second shifted series is holomorphic
in x. Its complex derivative therefore exists and is
continuous on the open horizon disk. Composing with the
real radius gives the true third derivative, including
the horizon itself and negative Re s, with no appeal to
causal weighted comparison.
-/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

theorem frob_second_radial_holomorphic {a K c:ℝ} (hot:a<3) {s H:ℂ} (S:s∈frobDisk a):
    DifferentiableOn ℂ (frobSecond a K c s H) (ball (0:ℂ) (frobRadius a K c)):=by
  unfold frobSecond
  apply Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 2)
  · intro n
    exact ((differentiable_id.pow n).const_mul _).differentiableOn
  · exact isOpen_ball
  · exact fun n x X=>frob_second_term_bound hot S (frob_radial_ball_norm X) n

def horizonThirdReal (a K c:ℝ) (s H:ℂ) (x:ℝ):ℂ:=deriv (frobSecond a K c s H) (x:ℂ)

theorem horizon_second_real_derivative {a K c r:ℝ} (hot:a<3) {s H:ℂ}
    (S:s∈frobDisk a) (R:r<frobRadius a K c) {x:ℝ} (X:x∈Icc 0 r):
    HasDerivAt (horizonSecondReal a K c s H) (horizonThirdReal a K c s H x) x:=
  ((frob_second_radial_holomorphic hot S).differentiableAt
    (isOpen_ball.mem_nhds (real_x_in_frob_ball R X))).hasDerivAt.comp_ofReal

theorem horizon_third_real_continuousOn {a K c r:ℝ} (hot:a<3) {s H:ℂ}
    (S:s∈frobDisk a) (R:r<frobRadius a K c):
    ContinuousOn (horizonThirdReal a K c s H) (Icc 0 r):=by
  have A:AnalyticOnNhd ℂ (frobSecond a K c s H) (ball (0:ℂ) (frobRadius a K c)):=
    (frob_second_radial_holomorphic hot S).analyticOnNhd isOpen_ball
  exact A.deriv.continuousOn.comp Complex.continuous_ofReal.continuousOn
    (fun x X=>real_x_in_frob_ball R X)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
