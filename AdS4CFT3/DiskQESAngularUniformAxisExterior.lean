import AdS4CFT3.DiskQESAngularModeUniformUVEstimate

/-!
# Common regular-axis exterior for a common source support gap

The exact Green coefficients become constant simultaneously
on a specified common axial strip when the physical entropy
shape force vanishes there. This includes the separately
normalized dipole. The amplitude is determined by the
actual value at a common interior reference radius, so no
uncontrolled mode-dependent exterior neighborhood is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem supported_axis_integral_zero {j : ℝ→ℝ} {b t : ℝ} (T : t∈Icc b 1)
    (Z : ∀x∈Icc b 1,j x=0) (f : ℝ→ℝ):
    (∫x in t..1,f x*j x)=0 := by
  calc
    _=∫x in t..1,(0:ℝ):=by
      apply intervalIntegral.integral_congr
      intro x X;rw [uIcc_of_le T.2] at X
      change f x*j x=0
      rw [Z x ⟨T.1.trans X.1,X.2⟩,mul_zero]
    _=0:=by simp

theorem common_axis_ordinary_exterior {n : ℝ} {j : ℝ→ℝ} (J : InteriorSource j)
    {b t : ℝ} (T : t∈Icc b 1) (Z : ∀x∈Icc b 1,j x=0):
    response n j t=exteriorAmplitude n j*U n t ∧
      responseSlope n j t=exteriorAmplitude n j*vel n t := by
  have A:=supported_axis_integral_zero T Z (anchorMode n)
  have C:=supported_axis_integral_zero T Z (U n)
  have D:= (integrands_cont n J).1
  have E:=intervalIntegral.integral_add_adjacent_intervals (D.intervalIntegrable (μ:=volume) 0 t)
    (D.intervalIntegrable (μ:=volume) t 1)
  rw [A,add_zero] at E
  change fromRim n j t=fromRim n j 1 at E
  change toAxis n j t=0 at C
  unfold response responseSlope exteriorAmplitude
  rw [E,C];constructor <;>ring

theorem common_axis_dipole_exterior {j : ℝ→ℝ} (J : InteriorSource j)
    {b t : ℝ} (T : t∈Icc b 1) (Z : ∀x∈Icc b 1,j x=0):
    Dipole.response j t=Dipole.axisAmplitude j*Dipole.axisMode t ∧
      Dipole.responseSlope j t=Dipole.axisAmplitude j*Dipole.axisSlope t := by
  have A:=supported_axis_integral_zero T Z Dipole.rimMode
  have C:=supported_axis_integral_zero T Z Dipole.axisMode
  have D:=(Dipole.compact_dipole_products J).1
  have E:=intervalIntegral.integral_add_adjacent_intervals (D.intervalIntegrable (μ:=volume) 0 t)
    (D.intervalIntegrable (μ:=volume) t 1)
  rw [A,add_zero] at E
  change Dipole.fromRim j t=Dipole.fromRim j 1 at E
  change Dipole.toAxis j t=0 at C
  unfold Dipole.response Dipole.responseSlope Dipole.axisAmplitude
  rw [E,C];constructor <;>ring

theorem actual_common_regular_axis_exterior {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {b : ℝ} (B : 0<b) (Z : ∀x∈Icc b 1,j x=0):
    ∃c:ℝ,∀t∈Ico b 1,positiveLeadingResponse n j t=c*U n t ∧ deriv (positiveLeadingResponse n j) t=c*vel n t := by
  by_cases E:n=1
  · subst n;refine ⟨Dipole.axisAmplitude j,?_⟩
    intro t T
    have X:t∈Ioo (0:ℝ) 1:=⟨B.trans_le T.1,T.2⟩
    have D:=common_axis_dipole_exterior J (show t∈Icc b 1 from ⟨T.1,T.2.le⟩) Z
    unfold positiveLeadingResponse;rw [if_pos rfl,(Dipole.dipole_response_deriv (Dipole.endpoint_dipole_split (Dipole.compact_dipole_endpoints J)) X).deriv]
    simpa only [Nat.cast_one,dipole_axis_mode_eq_U_one X,dipole_axis_slope_eq_vel_one X] using D
  · refine ⟨exteriorAmplitude n j,?_⟩
    intro t T
    have X:t∈Ioo (0:ℝ) 1:=⟨B.trans_le T.1,T.2⟩
    unfold positiveLeadingResponse;rw [if_neg E,(response_deriv n J X).deriv]
    exact common_axis_ordinary_exterior J (show t∈Icc b 1 from ⟨T.1,T.2.le⟩) Z

#print axioms actual_common_regular_axis_exterior
end AdS4CFT3.DiskQES.Angular
