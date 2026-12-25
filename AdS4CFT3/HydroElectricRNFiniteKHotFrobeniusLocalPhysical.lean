import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusResidualSum
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSeriesDeriv
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhysicalEquation
/-!
# Genuine horizon-normalized local RN EF analytic solution
The convergent complex series, with its true first and
second derivatives and vanishing ODE residual, gives a
genuine regular physical radial solution on any real
subinterval [0,r] strictly inside the convergence disk.
It has the prescribed future-horizon value H and the
exact regular horizon slope v₀H/(κ+2s), also for small
negative Re s. This proves the local analytic incoming
branch, without yet imposing a UV normalizability condition.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def horizonFieldReal (a K c:ℝ) (s H:ℂ) (x:ℝ):ℂ:=frobField a K c s H (x:ℂ)
def horizonSlopeReal (a K c:ℝ) (s H:ℂ) (x:ℝ):ℂ:=frobFirst a K c s H (x:ℂ)
def horizonSecondReal (a K c:ℝ) (s H:ℂ) (x:ℝ):ℂ:=frobSecond a K c s H (x:ℂ)

lemma frob_field_tip (a K c:ℝ) (s H:ℂ):frobField a K c s H 0=H:=by
  unfold frobField
  rw [tsum_eq_single 0]
  · simp [frobTerm,frobCoeff_zero]
  · intro n N
    simp [frobTerm,zero_pow N]

lemma frob_first_tip (a K c:ℝ) (s H:ℂ):
    frobFirst a K c s H 0=(hotV₀ a K c:ℂ)*H/((hotKappa a:ℂ)+2*s):=by
  unfold frobFirst
  rw [tsum_eq_single 0]
  · simp [frobFirstTerm,frobCoeff_first]
  · intro n N
    simp [frobFirstTerm,zero_pow N]

lemma real_x_in_frob_ball {a K c r x:ℝ} (R:r<frobRadius a K c) (X:x∈Icc 0 r):
    (x:ℂ)∈ball (0:ℂ) (frobRadius a K c):=by
  rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg X.1]
  exact X.2.trans_lt R

theorem horizon_field_real_derivatives {a K c r:ℝ} (hot:a<3) {s H:ℂ}
    (S:s∈frobDisk a) (R:r<frobRadius a K c) {x:ℝ} (X:x∈Icc 0 r):
    HasDerivAt (horizonFieldReal a K c s H) (horizonSlopeReal a K c s H x) x∧
    HasDerivAt (horizonSlopeReal a K c s H) (horizonSecondReal a K c s H x) x:=by
  have P:=frob_field_hasDerivAt (H:=H) hot S (real_x_in_frob_ball R X)
  have Q:=frob_first_hasDerivAt (H:=H) hot S (real_x_in_frob_ball R X)
  exact ⟨P.comp_ofReal,Q.comp_ofReal⟩

theorem actual_local_horizon_frobenius {a K c r:ℝ} (hot:a<3) {s H:ℂ}
    (S:s∈frobDisk a) (R0:0<r) (R:r<frobRadius a K c):
    HorizonRegularOn a K c s r (horizonFieldReal a K c s H) (horizonSlopeReal a K c s H)∧
    horizonFieldReal a K c s H 0=H∧
    horizonSlopeReal a K c s H 0=(hotV₀ a K c:ℂ)*H/((hotKappa a:ℂ)+2*s):=by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro x X
      exact (horizon_field_real_derivatives (H:=H) hot S R X).1.continuousAt.continuousWithinAt
    · intro x X
      exact (horizon_field_real_derivatives (H:=H) hot S R X).2.continuousAt.continuousWithinAt
    · intro x X
      have B:=real_x_in_frob_ball R (Ioo_subset_Icc_self X)
      have P:=horizon_field_real_derivatives (H:=H) hot S R (Ioo_subset_Icc_self X)
      refine ⟨horizonSecondReal a K c s H x,P.1,P.2,?_⟩
      have O:=frob_actual_complex_ODE (H:=H) hot S (frob_radial_ball_norm B)
      unfold horizonPoly horizonPolySlope horizonPotential
        horizonFieldReal horizonSlopeReal horizonSecondReal
      push_cast
      exact O
  · simpa only [horizonFieldReal,horizonSlopeReal,ofReal_zero] using
      And.intro (frob_field_tip a K c s H) (frob_first_tip a K c s H)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
