import AdS4CFT3.DiskQESAngularActualFinitePhysicalCorrection
import AdS4CFT3.DiskQESDipolePhysicalEntropy

/-!
# Uniform actual leading-mode interface for ordinary harmonics and dipoles

The true exceptional dipole Green solution differs from the
degenerate generic n=1 formula, but shares the same regular
homogeneous branch U_1 at the axis. Its true derivative is
vel_1 there. Both ordinary and dipole leading modes have genuine
physical measured response, UV cubic height, quadratic slope
and linear second derivative, plus an exact common form of the
regular homogeneous exterior. This permits a finite mixture of
incoming dipoles and ordinary positive harmonics without
artificially using the singular ±1 normalization.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

structure PositiveLeadingMode (n : ℕ) (j u : ℝ→ℝ) : Prop where
  source : InteriorSource j
  positive : 0<n
  physical : MixedPhysicalModeResponse n j u
  exterior : ∃c:ℝ,∀ᶠ t in 𝓝[<] (1:ℝ),u t=c*U n t ∧ deriv u t=c*vel n t
  rimJets : ∃c:ℝ,Tendsto (fun t=>u t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (c/3)) ∧
    Tendsto (fun t=>deriv u t/t^2) (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    Tendsto (fun t=>deriv (deriv u) t/t) (𝓝[>] (0:ℝ)) (𝓝 (2*c))

theorem ordinary_positive_leading_mode {n : ℕ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    PositiveLeadingMode n j (response n j) := by
  have N1:1<(n:ℝ):=by exact_mod_cast N
  have N0:0<n:=by omega
  have P:MixedPhysicalModeResponse n j (response n j):=by
    have M:MixedModeResponse n j (response n j):=by
      refine ⟨response_radial_C2 N1 J,?_⟩
      intro t T;exact response_equation N1 J T
    exact ⟨M,response_continuous_closed N1 J,response_measurable n J,response_uniform_cubic_bound N1 J,
      (response_measured_quad_quartic N1 J).1⟩
  refine ⟨J,N0,P,⟨exteriorAmplitude n j,?_⟩,⟨-toAxis n j 0,?_ ,?_,?_⟩⟩
  · filter_upwards [actual_axis_exterior n J,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [(response_deriv n J T).deriv]
    exact E
  · exact exact_response_cubic_rim N1 J
  · apply (response_slope_rim_asymptotic N1 J).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    rw [(response_deriv n J T).deriv]
  · have A:=actual_second_slope_rim N1 J
    rw [show -2*toAxis n j 0=2*(-toAxis n j 0) by ring] at A
    apply A.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    have E:deriv (response n j)=ᶠ[𝓝 t] responseSlope n j:=by
      filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      exact (response_deriv n J X).deriv
    rw [E.deriv_eq]

theorem dipole_axis_mode_eq_U_one {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    Dipole.axisMode t=U 1 t := by
  rw [Dipole.axisMode_B_one T]
  unfold U;ring

theorem dipole_axis_slope_eq_vel_one {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    Dipole.axisSlope t=vel 1 t := by
  have E:Dipole.axisMode=ᶠ[𝓝 t] U 1:=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using dipole_axis_mode_eq_U_one X
  rw [←(Dipole.axis_deriv ⟨T.1.le,T.2⟩).deriv,←(UD 1 T.1.le T.2).deriv]
  exact E.deriv_eq

theorem dipole_positive_leading_mode {j : ℝ→ℝ} (J : InteriorSource j):
    PositiveLeadingMode 1 j (Dipole.response j) := by
  have W:=Dipole.compact_dipole_endpoints J
  have S:=Dipole.endpoint_dipole_split W
  have P:MixedPhysicalModeResponse 1 j (Dipole.response j):=by
    have A:MixedModeResponse 1 j (Dipole.response j):=by
      refine ⟨Dipole.dipole_radial_C2 S,?_⟩
      intro t T;norm_num;exact Dipole.actual_weighted_dipole_equation S T
    refine ⟨A,Dipole.dipole_weighted_response_closed_cont W,(Dipole.measurable_dipole_response J.continuous.measurable).1,
      Dipole.dipole_weighted_uniform_cubic_bound W,?_⟩
    simpa only [Nat.cast_one,Dipole.leadingRadial,Dipole.leadingAngular] using (Dipole.dipole_measured_quad_quartic W J.continuous.measurable).1
  refine ⟨J,by norm_num,P,⟨Dipole.axisAmplitude j,?_⟩,⟨Dipole.rimAmplitude j,?_ ,?_,?_⟩⟩
  · filter_upwards [Dipole.dipole_axis_exterior J,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    norm_num only [Nat.cast_one]
    rw [(Dipole.dipole_response_deriv S T).deriv,←dipole_axis_mode_eq_U_one T,←dipole_axis_slope_eq_vel_one T]
    exact E
  · exact (Dipole.actual_dipole_leading_rim_jet J).1
  · apply (Dipole.actual_dipole_leading_rim_jet J).2.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    rw [(Dipole.dipole_response_deriv S T).deriv]
  · apply (Dipole.actual_dipole_second_rim J).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    have E:deriv (Dipole.response j)=ᶠ[𝓝 t] Dipole.responseSlope j:=by
      filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      exact (Dipole.dipole_response_deriv S X).deriv
    rw [E.deriv_eq]

def positiveLeadingResponse (n : ℕ) (j : ℝ→ℝ) : ℝ→ℝ :=
  if n=1 then Dipole.response j else response n j

theorem actual_positive_leading_mode {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j):
    PositiveLeadingMode n j (positiveLeadingResponse n j) := by
  by_cases E:n=1
  · subst n;simpa [positiveLeadingResponse] using dipole_positive_leading_mode J
  · have P:1<n:=by omega
    simpa [positiveLeadingResponse,E] using ordinary_positive_leading_mode P J

#print axioms dipole_axis_slope_eq_vel_one
#print axioms actual_positive_leading_mode
end AdS4CFT3.DiskQES.Angular
