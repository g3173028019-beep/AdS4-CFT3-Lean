import AdS4CFT3.ThermalHairBaldFamilyTraces
import AdS4CFT3.ThermalQuotientCriticalTemperature

/-!
# Reference operator on both sides of the bald critical temperature

Near τ=2 the Schwarzschild solution is nonextremal. The vacuum Jacobi
potential is just −9r²/4 and the lapse is one; mass/radius dependence
of the actual zero mode is kept. A physically nontrivial radius-
dependent Robin threshold follows for all finite-energy radial trials.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qSchwF_factor {R r : ℝ} (n : r≠0) : qSchwF R r=(r-R)*(r^2+r*R+R^2-1)/r := by
  unfold qSchwF qBlack qVacMass; field_simp [n]; ring

lemma qSchwF_pos {R r : ℝ} (A : 0<R) (N : 1<3*R^2) (p : R<r) : 0<qSchwF R r := by
  rw [qSchwF_factor (A.trans p).ne']
  apply div_pos (mul_pos (sub_pos.mpr p) _) (A.trans p)
  nlinarith [mul_nonneg (sub_nonneg.mpr p.le) (show 0≤r+2*R by linarith)]

lemma qSchwF_cont {R r : ℝ} (p : r≠0) : ContinuousAt (qSchwF R) r :=
  (qBlack_jet p (hasDerivAt_const r (qVacMass R))).continuousAt

lemma qSchw_metric_trace {μ : ℝ} (M : 0<μ) (R : ℝ) :
    Tendsto (fun r => ((1:ℝ)*(qSchwF R r/r^2)-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0) := by
  have I := tendsto_inv_atTop_zero (𝕜:=ℝ)
  have J := (bf_log_pow_over_r M 2).mul (I.neg.sub ((I.pow 2).const_mul (2*qVacMass R)))
  apply (show Tendsto (fun r => ((qCutScaleLog μ r)^2/r)*(-r⁻¹-2*qVacMass R*(r⁻¹)^2)) atTop (𝓝 0) by
    simpa only [zero_mul] using J).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r n
  unfold qSchwF qBlack; field_simp [n]; ring

lemma qSchwTrace_ratio {R : ℝ} (A : 0<R) (μ : ℝ) :
    (qSchwTrace R μ).response/(qSchwTrace R μ).source=qRadiusRobin μ R := by
  unfold qSchwTrace; dsimp; field_simp [(Real.rpow_pos_of_pos A (3/2:ℝ)).ne']

theorem qSchw_reference {μ R : ℝ} (M : 0<μ) (A : 0<R) (N : 1<3*R^2)
    (T : qRadiusSmall (qShapeShift R)) (K : 2*|qShapeShift R| *qRadiusCap<1) :
    QBFStabilityReference R μ (fun _ => 1) (qSchwF R) qSchwPotential (qSchwMode R) (qSchwTrace R μ) := by
  refine ⟨M,(Real.rpow_pos_of_pos A (3/2:ℝ)).ne',qSchwMode_trace A M T,qSchwMode_master A T,
    fun r p => (qSchwMode_positive A T K p.le).ne',?_,?_,?_,qSchw_derivative_cont A T,qSchw_metric_trace M R,?_⟩
  · intro r p
    exact (mul_pos (mul_pos zero_lt_one (sq_pos_of_pos (A.trans p))) (qSchwF_pos A N p)).le
  · exact (continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (fun _ p => (qSchwF_cont (A.trans p).ne').continuousWithinAt)
  · exact continuousOn_const.mul (continuousOn_id.pow 2)
  · have C := qSchwMode_horizon A T
    have F := (qSchwF_cont (R:=R) A.ne').tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi R))
    rw [qSchwF_factor A.ne',sub_self,zero_mul,zero_div] at F
    have v := qSchwMode_positive A T K le_rfl
    rw [qSchwMode,show qSchwZ R R=1 by simp [qSchwZ,A.ne']] at v
    exact ⟨1,_,_,v.ne',tendsto_const_nhds,F,C.1,C.2⟩

lemma qSchw_vacuum_controls :
    ∀ᶠ τ : ℝ in 𝓝 2, 1<3*(qVacR τ)^2 ∧ qRadiusSmall (qShapeShift (qVacR τ)) ∧
      2*|qShapeShift (qVacR τ)| *qRadiusCap<1 := by
  have R := qVacR_jet.continuousAt.tendsto; rw [qVacR_two] at R
  have Q := qShapeShift_jet.continuousAt.tendsto.comp R
  rw [show qShapeShift 1=0 by norm_num [qShapeShift]] at Q
  have S := Q.eventually qRadiusSmall_eventually
  have J := ((R.pow 2).const_mul 3).eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)<3*1^2))
  have H := ((Q.abs.const_mul 2).mul_const qRadiusCap).eventually (Iio_mem_nhds (by simp : 2*|(0:ℝ)| *qRadiusCap<1))
  exact J.and (S.and H)

theorem actual_vacuum_thermal_reference {μ : ℝ} (M : 0<μ) :
    ∀ᶠ τ : ℝ in 𝓝 2, QBFStabilityReference (qVacR τ) μ (fun _ => 1) (qSchwF (qVacR τ))
      qSchwPotential (qSchwMode (qVacR τ)) (qSchwTrace (qVacR τ) μ) := by
  filter_upwards [qSchw_vacuum_controls] with τ h
  exact qSchw_reference M (qVacR_positive τ) h.1 h.2.1 h.2.2

theorem actual_vacuum_principal_pos :
    ∀ᶠ τ : ℝ in 𝓝 2, ∀ r, qVacR τ<r → 0<qBFJacobiPrincipal (fun _ => 1) (qSchwF (qVacR τ)) r := by
  filter_upwards [qSchw_vacuum_controls] with τ h r p
  exact mul_pos (mul_pos zero_lt_one (sq_pos_of_pos ((qVacR_positive τ).trans p))) (qSchwF_pos (qVacR_positive τ) h.1 p)

#print axioms qSchw_reference
#print axioms actual_vacuum_thermal_reference
end
end AdS4CFT3.Scalar.Thermal
