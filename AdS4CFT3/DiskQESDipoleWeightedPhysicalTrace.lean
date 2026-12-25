import AdS4CFT3.DiskQESDipoleWeightedRimEnergy
import AdS4CFT3.DiskQESAngularWeightedRimTrace

/-!
# Actual regular dipole height and true physical cutoff trace

All endpoint-weighted dipole solutions have genuine vanishing
height at both physical endpoints, closed-chart continuity, and
uniform t³ boundary control. A compact-interior leading source
automatically satisfies those endpoint-weighted assumptions.
Consequently the first and third harmonic corrected graph has
the actual uniform inverse-radius trace for the z-level cutoff.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Dipole
open Harmonic RoughCutoff

theorem compact_dipole_endpoints {j : ℝ→ℝ} (J : Angular.InteriorSource j):EndpointDipoleSource j := by
  obtain ⟨A,B⟩:=compact_dipole_products J
  have J0:j 0=0:=by
    by_contra H;exact (lt_irrefl (0:ℝ)) (J.support (subset_tsupport j H)).1
  have J1:j 1=0:=by
    by_contra H;exact (lt_irrefl (1:ℝ)) (J.support (subset_tsupport j H)).2
  refine ⟨J.continuous.continuousOn,?_,?_,⟨0,?_⟩,⟨0,?_⟩⟩
  · simpa [J0] using A.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  · simpa [J0] using B.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  · simpa [J1] using A.continuousAt.continuousWithinAt.tendsto (x:=(1:ℝ)) (s:=Iio (1:ℝ))
  · simpa [J1] using B.continuousAt.continuousWithinAt.tendsto (x:=(1:ℝ)) (s:=Iio (1:ℝ))

theorem dipole_weighted_axis_height_zero {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (response j) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C:Continuous axisMode:=by unfold axisMode;fun_prop
  have H:=C.continuousAt.continuousWithinAt.tendsto (x:=(1:ℝ)) (s:=Iio (1:ℝ))
  have Z:axisMode 1=0:=by simp [axisMode]
  rw [Z] at H
  have L:=(dipole_weighted_axis_height_scaled S).mul H;rw [mul_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  exact div_mul_cancel₀ _ (axis_positive ⟨T.1.le,T.2⟩).ne'

theorem dipole_response_endpoints (j : ℝ→ℝ):response j 0=0 ∧ response j 1=0 := by
  constructor <;>simp [response,fromRim,toAxis,rimMode,axisMode,seed]

theorem dipole_weighted_response_closed_cont {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    ContinuousOn (response j) (Icc 0 1) := by
  obtain ⟨E,F⟩:=dipole_response_endpoints j
  intro t T
  rcases T.1.lt_or_eq with A|rfl
  · rcases T.2.lt_or_eq with B|rfl
    · exact (dipole_response_deriv (endpoint_dipole_split S) ⟨A,B⟩).continuousAt.continuousWithinAt
    · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1⊆Iic 1 from fun _ X=>X.2)
      apply continuousWithinAt_Iio_iff_Iic.mp
      change Tendsto _ _ (𝓝 (response j 1))
      rw [F];exact dipole_weighted_axis_height_zero S
  · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1⊆Ici 0 from fun _ X=>X.1)
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto _ _ (𝓝 (response j 0))
    rw [E];exact dipole_weighted_rim_height_zero S

theorem dipole_weighted_uniform_cubic_bound {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    ∃K≥0,∀t∈Icc (0:ℝ) 1,|response j t|≤K*t^3 := by
  have H:=(dipole_weighted_rim_cubic_height S).norm
  have V:=H.eventually_lt_const (show ‖-toAxis j 0/3‖<‖-toAxis j 0/3‖+1 by linarith)
  obtain ⟨b,B,L⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp V
  obtain ⟨D,Db⟩:=isCompact_Icc.exists_bound_of_continuousOn (dipole_weighted_response_closed_cont S)
  let C:=‖-toAxis j 0/3‖+1
  let K:=max C (|D|/b^3)
  have K0:0≤K:=(show 0≤C by unfold C;positivity).trans (le_max_left _ _)
  refine ⟨K,K0,?_⟩
  intro t T
  rcases T.1.lt_or_eq with P|rfl
  · by_cases E:t<b
    · have W:=L (show t∈Ioo (0:ℝ) b from ⟨P,E⟩)
      change ‖response j t/t^3‖<C at W
      rw [norm_div,Real.norm_of_nonneg (pow_nonneg T.1 _),Real.norm_eq_abs] at W
      exact ((div_lt_iff₀ (pow_pos P _)).mp W).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg T.1 _))
    · have W:b≤t:=le_of_not_gt E
      have V:0<b^3:=pow_pos B _
      have X:b^3≤t^3:=pow_le_pow_left₀ B.le W _
      calc
        |response j t|≤D:=by simpa only [Real.norm_eq_abs] using Db t T
        _≤|D|:=le_abs_self _
        _=(|D|/b^3)*b^3:=(div_mul_cancel₀ _ V.ne').symm
        _≤(|D|/b^3)*t^3:=mul_le_mul_of_nonneg_left X (by positivity)
        _≤K*t^3:=mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg T.1 _)
  · simp [(dipole_response_endpoints j).1]

def correctedHeight (j k l : ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) :=
  eps*response j x.1*cos x.2+(-eps^3)*response k x.1*cos x.2+
    Angular.responseCombination (-eps^3) 3 l x.1 x.2

theorem scaled_dipole_bound {j : ℝ→ℝ} (S : EndpointDipoleSource j) (c : ℝ):
    ∃K≥0,∀t∈Icc (0:ℝ) 1,∀φ,|c*response j t*cos φ|≤K*t^3 := by
  obtain ⟨A,A0,HA⟩:=dipole_weighted_uniform_cubic_bound S
  refine ⟨|c| * A,by positivity,?_⟩
  intro t T φ;rw [abs_mul,abs_mul]
  calc
    _≤|c| * |response j t| * 1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)
    _≤|c| * (A*t^3):=by rw [mul_one];exact mul_le_mul_of_nonneg_left (HA t T) (abs_nonneg _)
    _=_:=by ring

theorem actual_dipole_corrected_uniform_bound {j k l : ℝ→ℝ} (J : EndpointDipoleSource j)
    (K : EndpointDipoleSource k) (L : Angular.EndpointWeightedSource 3 l) (eps : ℝ):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|correctedHeight j k l eps (t,φ)|≤C*t^3 := by
  obtain ⟨A,A0,HA⟩:=scaled_dipole_bound J eps
  obtain ⟨B,B0,HB⟩:=scaled_dipole_bound K (-eps^3)
  obtain ⟨D,D0,HD⟩:=Angular.scaled_weighted_harmonic_bound (by norm_num:1<(3:ℝ)) L (-eps^3)
  exact ⟨A+B+D,by positivity,Angular.two_bound_add (add_nonneg A0 B0) D0 (Angular.two_bound_add A0 B0 HA HB) HD⟩

theorem actual_dipole_physical_trace {j : ℝ→ℝ} (J : Angular.InteriorSource j) (eps : ℝ):
    ∃m M C,∀φ,Trace (inverseRadiusRay (correctedHeight j (generatedOne j) (generatedThree j) eps) φ) 1 m M C := by
  obtain ⟨K,L⟩:=dipole_actual_generated_endpoints J
  obtain ⟨C,C0,B⟩:=actual_dipole_corrected_uniform_bound (compact_dipole_endpoints J) K L eps
  exact ⟨exp (-C),exp C,exp C*C,Angular.uniform_log_radius_trace C0 B⟩

#print axioms actual_dipole_physical_trace
end AdS4CFT3.DiskQES.Dipole
