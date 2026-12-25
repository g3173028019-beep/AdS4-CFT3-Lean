import AdS4CFT3.DiskQESDipoleWeakStationarity

/-!
# Actual dipole measured weak entropy cancellation on the full disk

The n=1 angular projection, including the third harmonic, uses
ordinary cosine and sine orthogonality, while the radial weak
identity uses the true exceptional dipole Green kernel. With
finite 2D measured energies and source products, the full cross
term cancels against the actual affine entropy force. The third
harmonic cannot add a spurious cross contribution.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Dipole
open Harmonic

local instance dipoleWeakFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem dipole_full_cross_projection (j v z : ℝ→ℝ)
    (I:Integrable (fullCross (leadingRadial j) (leadingAngular j)
      (correctingRadial 1 v z) (correctingAngular 1 v z)) diskMeasure):
    (∫x,fullCross (leadingRadial j) (leadingAngular j)
      (correctingRadial 1 v z) (correctingAngular 1 v z) x ∂diskMeasure)=
      π*(∫t in (0:ℝ)..1,responsePair j v t) := by
  unfold diskMeasure at *
  rw [integral_prod _ I,intervalIntegral.integral_of_le zero_le_one]
  rw [show (∫t in Ioc (0:ℝ) 1,responsePair j v t)=(∫t in Ioo (0:ℝ) 1,responsePair j v t) from integral_Ioc_eq_integral_Ioo,
    ←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  have E:(fun φ:ℝ=>fullCross (leadingRadial j) (leadingAngular j)
      (correctingRadial 1 v z) (correctingAngular 1 v z) (t,φ))=
      (fun φ=>crossDensity t (deriv (response j) t*cos ((1:ℝ)*φ))
        (-(1:ℝ)*response j t*sin ((1:ℝ)*φ))
        (deriv v t*cos (1*φ)+deriv z t*cos (3*1*φ))
        (-1*v t*sin (1*φ)-3*1*z t*sin (3*1*φ))):=by
    funext φ;simp only [fullCross,leadingRadial,leadingAngular,correctingRadial,correctingAngular,harmonicJetR,harmonicJetA,waveFlux,wave,
      crossModeR,crossModeA,mul_zero,zero_mul,add_zero,zero_add]
  change (∫φ in Ioc (0:ℝ) (2*π),fullCross (leadingRadial j) (leadingAngular j)
      (correctingRadial 1 v z) (correctingAngular 1 v z) (t,φ))=π*responsePair j v t
  have H:=actual_cross_projection (show 0<(1:ℕ) by norm_num) t (response j t) (deriv (response j) t)
    (v t) (deriv v t) (z t) (deriv z t)
  norm_num only [Nat.cast_one] at H
  rw [E,←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  unfold responsePair
  simpa only [mul_one,one_mul] using H

theorem dipole_projected_source_integrable {j v z : ℝ→ℝ} (J : Angular.InteriorSource j)
    (V : ContinuousOn v (Icc 0 1)) (Z : ContinuousOn z (Icc 0 1))
    (MV : Measurable v) (MZ : Measurable z):
    Integrable (projectedSourceCross 1 j v z) diskMeasure := by
  obtain ⟨A,HA⟩:=isCompact_Icc.exists_bound_of_continuousOn (J.continuous.continuousOn (s:=Icc (0:ℝ) 1))
  obtain ⟨B,HB⟩:=isCompact_Icc.exists_bound_of_continuousOn V
  obtain ⟨C,HC⟩:=isCompact_Icc.exists_bound_of_continuousOn Z
  have U:=J.continuous.measurable
  have E:Measurable (projectedSourceCross 1 j v z):=by
    unfold projectedSourceCross crossModeR
    exact ((U.comp measurable_fst).mul (measurable_cos.comp (measurable_const.mul measurable_snd))).mul
      (((MV.comp measurable_fst).mul (measurable_cos.comp (measurable_const.mul measurable_snd))).add
        ((MZ.comp measurable_fst).mul (measurable_cos.comp (measurable_const.mul measurable_snd))))
  apply (integrable_const (|A| *(|B|+|C|))).mono' E.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have T:=Ioo_subset_Icc_self X
  have D1:‖j x.1‖≤|A|:=(HA _ T).trans (le_abs_self _)
  have D2:‖v x.1‖≤|B|:=(HB _ T).trans (le_abs_self _)
  have D3:‖z x.1‖≤|C|:=(HC _ T).trans (le_abs_self _)
  have X0:‖cos (1*x.2)‖ ≤1:=by rw [Real.norm_eq_abs];exact abs_cos_le_one _
  have X3:‖cos (3*1*x.2)‖ ≤1:=by rw [Real.norm_eq_abs];exact abs_cos_le_one _
  unfold projectedSourceCross crossModeR
  rw [norm_mul,norm_mul]
  have E1:‖j x.1‖ *‖cos (1*x.2)‖ ≤|A|:=
    (mul_le_mul D1 X0 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
  apply mul_le_mul E1 _ (norm_nonneg _) (abs_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add ((mul_le_mul D2 X0 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _))
    ((mul_le_mul D3 X3 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _))

theorem dipole_harmonic_weak_cancellation {j v z : ℝ→ℝ} (J : EndpointDipoleSource j)
    (V : ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v t)
    (UV : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)) {axis : ℝ} (IR : Tendsto v (𝓝[<] (1:ℝ)) (𝓝 axis))
    (I : Integrable (fullCross (leadingRadial j) (leadingAngular j)
      (correctingRadial 1 v z) (correctingAngular 1 v z)) diskMeasure)
    (J0 : Integrable (projectedSourceCross 1 j v z) diskMeasure)
    (I1 : IntervalIntegrable (responsePair j v) volume 0 1)
    (J1 : IntervalIntegrable (fun t=>j t*v t) volume 0 1):
    (∫x,fullCross (leadingRadial j) (leadingAngular j)
      (correctingRadial 1 v z) (correctingAngular 1 v z) x ∂diskMeasure)+harmonicSourceValue 1 j v z=0 := by
  unfold harmonicSourceValue
  have H:=actual_full_source_cross (show 0<(1:ℕ) by norm_num) j v z J0
  norm_num only [Nat.cast_one] at H
  rw [dipole_full_cross_projection j v z I,H,←mul_add,dipole_weak_response_source J V UV IR I1 J1,mul_zero]

theorem dipole_self_cross_formula (j : ℝ→ℝ):
    fullCross (leadingRadial j) (leadingAngular j)
      (correctingRadial 1 (response j) (fun _=>0)) (correctingAngular 1 (response j) (fun _=>0))=
      (fun x=>2*fullQuad (leadingRadial j) (leadingAngular j) x) := by
  funext x
  unfold fullCross crossDensity fullQuad quadratic leadingRadial leadingAngular correctingRadial correctingAngular
    crossModeR crossModeA harmonicJetR harmonicJetA waveFlux wave
  simp;ring

theorem dipole_weak_leading_shape {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    2*(∫x,fullQuad (leadingRadial j) (leadingAngular j) x ∂diskMeasure)+source0 j=0 := by
  have S:=compact_dipole_endpoints J
  have M:=J.continuous.measurable
  have I:=(dipole_measured_quad_quartic S M).1
  have MS:=(measurable_dipole_response M).1
  have E:=dipole_projected_source_integrable (z:=fun _=>0) J (dipole_weighted_response_closed_cont S)
    (continuous_const.continuousOn (s:=Icc (0:ℝ) 1)) MS measurable_const
  have D:Integrable (fullCross (leadingRadial j) (leadingAngular j)
      (correctingRadial 1 (response j) (fun _=>0)) (correctingAngular 1 (response j) (fun _=>0))) diskMeasure:=by
    rw [dipole_self_cross_formula];exact I.const_mul 2
  have H:=dipole_harmonic_weak_cancellation S (fun t T=>(dipole_response_deriv (endpoint_dipole_split S) T).differentiableAt)
    (dipole_weighted_rim_height_zero S) (dipole_weighted_axis_height_zero S) D E
    (dipole_response_pair_integrable S S M M) (dipole_source_pair_integrable J S)
  rw [dipole_self_cross_formula,integral_const_mul] at H
  exact H

#print axioms dipole_harmonic_weak_cancellation
#print axioms dipole_weak_leading_shape
end AdS4CFT3.DiskQES.Dipole
