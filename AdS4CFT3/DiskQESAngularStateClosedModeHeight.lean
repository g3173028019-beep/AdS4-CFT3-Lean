import AdS4CFT3.DiskQESAngularStateModeAxisHeightTrace
import AdS4CFT3.DiskQESAngularStateZeroModeHeightBound
import AdS4CFT3.DiskQESAngularStateModeC1HardyHeight

/-!
# Closed physical heights of the genuine C¹ state response modes
Each actual global measured state mode has a continuous
closed-chart representative: the positive frequencies
vanish at the axis, while q=0 retains its derived regular
finite axis value. Extension preserves the physical
interior measured height and actual derivative. The
resulting positive modes have measured weighted energy
bounds even though their second derivative may only
exist almost everywhere.
-/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def closedStateModeHeight (v : ℝ→ℝ) (axis : ℝ) (t : ℝ) :=
  if t≤0 then 0 else if t<1 then v t else axis

theorem closed_state_mode_height_interior {v : ℝ→ℝ} {axis t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    closedStateModeHeight v axis t=v t:=by simp [closedStateModeHeight,not_le.mpr T.1,T.2]

theorem closed_state_mode_height_continuous {v : ℝ→ℝ} {axis : ℝ}
    (VC : ∀t∈Ioo (0:ℝ) 1,ContinuousAt v t)
    (L0 : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0))
    (L1 : Tendsto v (𝓝[<] (1:ℝ)) (𝓝 axis)):
    Continuous (closedStateModeHeight v axis) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases T:t∈Ioo (0:ℝ) 1
  · apply (VC t T).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact closed_state_mode_height_interior X
  by_cases E:t=0
  · subst t
    rw [continuousAt_iff_continuous_left'_right']
    have Z:closedStateModeHeight v axis 0=0:=by simp [closedStateModeHeight]
    constructor
    · change Tendsto (closedStateModeHeight v axis) (𝓝[<] (0:ℝ)) (𝓝 (closedStateModeHeight v axis 0))
      rw [Z]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x X
      simp [closedStateModeHeight,(show x<0 from X).le]
    · change Tendsto (closedStateModeHeight v axis) (𝓝[>] (0:ℝ)) (𝓝 (closedStateModeHeight v axis 0))
      rw [Z]
      apply L0.congr'
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x X
      exact (closed_state_mode_height_interior X).symm
  by_cases E1:t=1
  · subst t
    rw [continuousAt_iff_continuous_left'_right']
    have Z:closedStateModeHeight v axis 1=axis:=by simp [closedStateModeHeight]
    constructor
    · change Tendsto (closedStateModeHeight v axis) (𝓝[<] (1:ℝ)) (𝓝 (closedStateModeHeight v axis 1))
      rw [Z]
      apply L1.congr'
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x X
      exact (closed_state_mode_height_interior X).symm
    · change Tendsto (closedStateModeHeight v axis) (𝓝[>] (1:ℝ)) (𝓝 (closedStateModeHeight v axis 1))
      rw [Z]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x X
      have Y:1<x:=X
      simp [closedStateModeHeight,not_le.mpr (zero_lt_one.trans Y),not_lt.mpr Y.le]
  have N:t<0 ∨ 1<t:=by
    by_contra Q
    push_neg at Q
    exact T ⟨lt_of_le_of_ne Q.1 (Ne.symm E),lt_of_le_of_ne Q.2 E1⟩
  rcases N with N|N
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds N] with x X
    simp [closedStateModeHeight,(show x<0 from X).le]
  · apply (continuousAt_const (y:=axis)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds N] with x X
    have Y:1<x:=X
    simp [closedStateModeHeight,not_le.mpr (zero_lt_one.trans Y),not_lt.mpr Y.le]

theorem closed_state_mode_height_derivative {v : ℝ→ℝ} {axis t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    deriv (closedStateModeHeight v axis) t=deriv v t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  exact closed_state_mode_height_interior X

theorem actual_closed_state_mode_height_measured {q : ℕ} {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode q F f g v) (axis : ℝ):
    closedStateModeHeight v axis=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f ∧
      deriv (closedStateModeHeight v axis)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g := by
  constructor
  · filter_upwards [V.measured,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t X T
    exact (closed_state_mode_height_interior T).trans X
  · filter_upwards [V.derivative,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t X T
    exact (closed_state_mode_height_derivative T).trans X

#print axioms closed_state_mode_height_continuous
#print axioms actual_closed_state_mode_height_measured
end AdS4CFT3.DiskQES.Angular
