import AdS4CFT3.DiskQESFeedbackEnergyIdentity

/-!
# Uniform O(ε³) remainder for the true nonlocal QES entropy

The exact self-consistent on-shell energy identity supplies the
O(ε) and O(ε²) coefficients from the actual radial inverse and
the input entropy Hessian. Bound every integral remainder in the
physical closed hemisphere, including both singular endpoints.
This justifies the semiclassical entropy expansion for the
nonlocal quadratic bulk entropy model without a formal power series.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear

theorem tail_bound {j : ℝ→ℝ} {M : ℝ} (M0 : 0≤M) (H : ∀t∈Icc (0:ℝ) 1,|j t|≤M)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) : |tailSource j t|≤M := by
  have E (s : ℝ) (S : s∈uIoc t 1) : ‖j s‖≤M := by
    rw [uIoc_of_le T.2] at S
    rw [Real.norm_eq_abs]; exact H s ⟨T.1.trans S.1.le,S.2⟩
  have F:=intervalIntegral.norm_integral_le_of_norm_le_const E
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr T.2)] at F
  exact F.trans (mul_le_of_le_one_right M0 (by linarith only [T.1]))

theorem regular_energy_bound {j : ℝ→ℝ} {M : ℝ} (M0 : 0≤M)
    (H : ∀t∈Icc (0:ℝ) 1,|j t|≤M) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |regularEnergy j t|≤M^2 := by
  unfold regularEnergy; rw [abs_mul,abs_neg,pow_two]
  exact mul_le_mul (tail_bound M0 H T) (bounded_slope M0 H T) (abs_nonneg _) M0

theorem integrated_jacobi_bound {j : ℝ→ℝ} {M : ℝ} (M0 : 0≤M)
    (H : ∀t∈Icc (0:ℝ) 1,|j t|≤M) : |integratedJacobi j|≤M^2 := by
  have E (t : ℝ) (T : t∈uIoc (0:ℝ) 1) : ‖regularEnergy j t‖≤M^2 := by
    rw [uIoc_of_le zero_le_one] at T; rw [Real.norm_eq_abs]
    exact regular_energy_bound M0 H (Ioc_subset_Icc_self T)
  have F:=intervalIntegral.norm_integral_le_of_norm_le_const E
  simpa [integratedJacobi,Real.norm_eq_abs] using F

theorem pair_sup_bound (d : FeedbackData) {h k : ℝ→ℝ} {A B : ℝ}
    (A0 : 0≤A) (B0 : 0≤B)
    (H : ∀t∈Icc (0:ℝ) 1, |h t|≤A) (K : ∀t∈Icc (0:ℝ) 1, |k t|≤B) :
    |kernelPair d h k|≤A*d.kernelBound*B := by
  have E (t : ℝ) (T : t∈uIoc (0:ℝ) 1) : ‖h t*kernelAct d k t‖≤A*d.kernelBound*B := by
    rw [uIoc_of_le zero_le_one] at T
    rw [Real.norm_eq_abs,abs_mul,mul_assoc]
    exact mul_le_mul (H t (Ioc_subset_Icc_self T)) (kernel_action_bound d B0 K (Ioc_subset_Icc_self T))
      (abs_nonneg _) A0
  have F:=intervalIntegral.norm_integral_le_of_norm_le_const E
  simpa [kernelPair,Real.norm_eq_abs] using F

theorem cubic_density_bound {j : ℝ→ℝ} (eps : ℝ) {M : ℝ} (M0 : 0≤M)
    (H : ∀t∈Icc (0:ℝ) 1,|j t|≤M) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |cubicDensity eps j t|≤M^4/2 := by
  have D : 1≤1+sqrt (discriminant eps j t):=le_add_of_nonneg_right (sqrt_nonneg _)
  have DD : 0<2*(1+sqrt (discriminant eps j t))^2:=by positivity
  have T2 : t^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr T.2) (show 0≤1+t by linarith [T.1])]
  have E:=regular_energy_bound M0 H T
  have E2 : (regularEnergy j t)^2≤M^4 := by
    rw [←sq_abs (regularEnergy j t),show M^4=(M^2)^2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) E _
  have Q : t^2*(regularEnergy j t)^2≤M^4 :=
    (mul_le_of_le_one_left (sq_nonneg _) T2).trans E2
  have R : 2≤2*(1+sqrt (discriminant eps j t))^2 := by nlinarith only [D,sq_nonneg (sqrt (discriminant eps j t))]
  unfold cubicDensity
  rw [abs_div,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),abs_of_pos DD]
  apply (div_le_iff₀ DD).mpr
  have U := mul_le_mul_of_nonneg_left R (show 0≤M^4/2 by positivity)
  linarith only [Q,U]

theorem cubic_integral_bound {j : ℝ→ℝ} (eps : ℝ) {M : ℝ} (M0 : 0≤M)
    (H : ∀t∈Icc (0:ℝ) 1,|j t|≤M) :
    |∫t in (0:ℝ)..1,cubicDensity eps j t|≤M^4/2 := by
  have E (t : ℝ) (T : t∈uIoc (0:ℝ) 1) : ‖cubicDensity eps j t‖≤M^4/2 := by
    rw [uIoc_of_le zero_le_one] at T; rw [Real.norm_eq_abs]
    exact cubic_density_bound eps M0 H (Ioc_subset_Icc_self T)
  have F:=intervalIntegral.norm_integral_le_of_norm_le_const E
  simpa [Real.norm_eq_abs] using F

def entropyThirdBound (d : FeedbackData) (eps : ℝ) :=
  d.kernelBound*(leadingError d eps)^2/2+
    2*eps^3*d.kernelBound^2*(forceBound d)^2+
    eps^3*(forceBound d)^4/2

theorem actual_feedback_entropy_error {d : FeedbackData} (Sym : SymmetricKernel d)
    {eps : ℝ} (S : SmallCoupling d eps) :
    |feedbackEntropy S+(eps/2)*integratedJacobi d.base-
      eps^2*kernelPair d (leadingShape d) (leadingShape d)/2|≤entropyThirdBound d eps := by
  have L : 0≤leadingError d eps:=by
    unfold leadingError; have E:=S.positive; have F:=force_bound_nonneg d; have K:=d.kernelBound_nonneg; positivity
  have P : |kernelPair d (fun t=>physicalHeight S t-eps*leadingShape d t) (fun t=>physicalHeight S t-eps*leadingShape d t)|≤leadingError d eps*d.kernelBound*leadingError d eps :=
    pair_sup_bound d L L (fun t T=>leading_shape_error S T) (fun t T=>leading_shape_error S T)
  have B : 0≤2*eps*d.kernelBound*forceBound d := by
    have E:=S.positive; have F:=force_bound_nonneg d; have K:=d.kernelBound_nonneg; positivity
  have Kb (t : ℝ) (T : t∈Icc (0:ℝ) 1) :
      |kernelAct d (physicalHeight S) t|≤2*eps*d.kernelBound*forceBound d := by
    have Z : 0≤2*eps*forceBound d := by have E:=S.positive; have F:=force_bound_nonneg d; positivity
    have H:=kernel_action_bound d Z (fun t _=>fixed_height_bound S t) T
    nlinarith only [H]
  have J:=integrated_jacobi_bound B Kb
  have C:=cubic_integral_bound eps (force_bound_nonneg d) (fun t T=>source_bound d (feedbackProfile S) T)
  rw [feedback_exact_energy_identity Sym S]
  have E : -(eps/2)*integratedJacobi d.base+
      eps^2*kernelPair d (leadingShape d) (leadingShape d)/2-
      kernelPair d (fun t=>physicalHeight S t-eps*leadingShape d t) (fun t=>physicalHeight S t-eps*leadingShape d t)/2-
      (eps/2)*integratedJacobi (kernelAct d (physicalHeight S))+
      eps^3*(∫t in (0:ℝ)..1,cubicDensity eps (sourceOf d (feedbackProfile S)) t)+
      (eps/2)*integratedJacobi d.base-eps^2*kernelPair d (leadingShape d) (leadingShape d)/2 =
      (-kernelPair d (fun t=>physicalHeight S t-eps*leadingShape d t) (fun t=>physicalHeight S t-eps*leadingShape d t)/2-
      (eps/2)*integratedJacobi (kernelAct d (physicalHeight S)))+
      eps^3*(∫t in (0:ℝ)..1,cubicDensity eps (sourceOf d (feedbackProfile S)) t) := by ring
  rw [E]; apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_div,abs_neg,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_mul,abs_of_pos (half_pos S.positive),
    abs_mul,abs_of_pos (pow_pos S.positive _)]
  unfold entropyThirdBound
  have P1:=mul_le_mul_of_nonneg_left P (by norm_num : (0:ℝ)≤1/2)
  have J1:=mul_le_mul_of_nonneg_left J (half_pos S.positive).le
  have C1:=mul_le_mul_of_nonneg_left C (pow_nonneg S.positive.le 3)
  nlinarith only [P1,J1,C1]

#print axioms actual_feedback_entropy_error
end AdS4CFT3.DiskQES.Nonlinear
