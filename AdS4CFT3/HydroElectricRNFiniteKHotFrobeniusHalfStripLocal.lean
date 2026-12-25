import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripODE
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusLocalPhysical
/-!
# Actual ingoing chart with unrestricted real oscillation scale

Convert the uniform half-strip complex series to a true local
real-radius solution, including the regular future-horizon slope.
This uses the same horizon field, not a changed normalization.
-/
noncomputable section
set_option maxHeartbeats 140000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

theorem incoming_real_derivatives {a K c r : ℝ} (hot : a < 3) {s H : ℂ}
    (S : s ∈ incomingHalfStrip a) (R : r < frobRadius a K c)
    {x : ℝ} (X : x ∈ Icc 0 r) :
    HasDerivAt (horizonFieldReal a K c s H) (horizonSlopeReal a K c s H x) x ∧
      HasDerivAt (horizonSlopeReal a K c s H) (horizonSecondReal a K c s H x) x := by
  obtain ⟨L,D⟩ := incoming_radial_derivatives (H:=H) hot S (real_x_in_frob_ball R X)
  exact ⟨L.comp_ofReal,D.comp_ofReal⟩

theorem incoming_real_equation {a K c r : ℝ} (hot : a < 3) {s H : ℂ}
    (S : s ∈ incomingOpenHalfStrip a) (R : r < frobRadius a K c)
    {x : ℝ} (X : x ∈ Icc 0 r) :
    (horizonPoly a x:ℂ)*horizonSecondReal a K c s H x+
      ((horizonPolySlope a x:ℂ)+2*s)*horizonSlopeReal a K c s H x-
      (horizonPotential a K c x:ℂ)*horizonFieldReal a K c s H x=0 := by
  have E := incoming_actual_complex_ODE (H:=H) hot S (frob_radial_ball_norm (real_x_in_frob_ball R X))
  unfold horizonPoly horizonPolySlope horizonPotential
    horizonFieldReal horizonSlopeReal horizonSecondReal
  push_cast
  exact E

theorem incoming_local_horizon {a K c r : ℝ} (hot : a < 3) {s H : ℂ}
    (S : s ∈ incomingOpenHalfStrip a) (R : r < frobRadius a K c) :
    HorizonRegularOn a K c s r (horizonFieldReal a K c s H) (horizonSlopeReal a K c s H) ∧
      horizonFieldReal a K c s H 0=H ∧
      horizonSlopeReal a K c s H 0=(hotV₀ a K c:ℂ)*H/((hotKappa a:ℂ)+2*s) := by
  have J := fun x (X:x∈Icc 0 r) => incoming_real_derivatives (H:=H) hot (incoming_open_mem S) R X
  refine ⟨⟨fun x X => (J x X).1.continuousAt.continuousWithinAt,
    fun x X => (J x X).2.continuousAt.continuousWithinAt,?_⟩,?_⟩
  · intro x X
    have P := J x (Ioo_subset_Icc_self X)
    exact ⟨horizonSecondReal a K c s H x,P.1,P.2,incoming_real_equation hot S R
      (Ioo_subset_Icc_self X)⟩
  · simpa only [horizonFieldReal,horizonSlopeReal,ofReal_zero] using
      And.intro (frob_field_tip a K c s H) (frob_first_tip a K c s H)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
