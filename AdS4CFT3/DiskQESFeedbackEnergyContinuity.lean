import AdS4CFT3.DiskQESFeedbackEntropyBound

/-!
# Uniform stability of true Jacobi and cubic densities under bulk-source feedback

For arbitrary continuous radial sources j,k bounded by M and whose
difference is bounded by δ, the actual integrated Jacobi energies
differ by at most 2Mδ. The nonlinear cubic density also has a uniform
ε² denominator correction and an explicit Lipschitz response to the
state-dependent source. These bounds justify a true third-order limit
of the optimized bulk-feedback entropy, rather than interchanging a
formal expansion with the singular radial integral.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear
open AnnularRT

theorem tail_sub {j k : ℝ→ℝ} (J : Continuous j) (K : Continuous k) (t : ℝ) :
    tailSource j t-tailSource k t=tailSource (fun x=>j x-k x) t := by
  unfold tailSource; rw [intervalIntegral.integral_sub (J.intervalIntegrable ..) (K.intervalIntegrable ..)]

theorem tail_scale (j : ℝ→ℝ) (c t : ℝ) :
    tailSource (fun x=>c*j x) t=c*tailSource j t := by
  unfold tailSource; rw [intervalIntegral.integral_const_mul]

theorem jacobi_scale (j : ℝ→ℝ) (c : ℝ) :
    integratedJacobi (fun x=>c*j x)=c^2*integratedJacobi j := by
  unfold integratedJacobi regularEnergy
  simp_rw [tail_scale,slope_scale,show ∀t:ℝ,-(c*tailSource j t)*(c*slope j t)=c^2*(-tailSource j t*slope j t) by intro t; ring]
  rw [intervalIntegral.integral_const_mul]

theorem density_source_difference {j k : ℝ→ℝ} (J : Continuous j) (K : Continuous k)
    {M δ : ℝ} (M0 : 0≤M) (D0 : 0≤δ)
    (Bj : ∀t∈Icc (0:ℝ) 1,|j t|≤M) (Bk : ∀t∈Icc (0:ℝ) 1,|k t|≤M)
    (Bd : ∀t∈Icc (0:ℝ) 1,|j t-k t|≤δ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |regularEnergy j t-regularEnergy k t|≤2*M*δ := by
  have A:=tail_bound M0 Bk T
  have B:=bounded_slope M0 Bj T
  have C:=tail_bound D0 Bd T
  have E:=bounded_slope D0 Bd T
  rw [←tail_sub J K] at C
  rw [←slope_sub J K] at E
  unfold regularEnergy
  rw [show -tailSource j t*slope j t-(-tailSource k t*slope k t)=
    -(tailSource j t-tailSource k t)*slope j t-tailSource k t*(slope j t-slope k t) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_neg,abs_mul]
  have F:=mul_le_mul C B (abs_nonneg _) D0
  have G:=mul_le_mul A E (abs_nonneg _) M0
  linarith only [F,G,mul_comm M δ]

theorem integrated_source_difference {j k : ℝ→ℝ} (J : Continuous j) (K : Continuous k)
    {M δ : ℝ} (M0 : 0≤M) (D0 : 0≤δ)
    (Bj : ∀t∈Icc (0:ℝ) 1,|j t|≤M) (Bk : ∀t∈Icc (0:ℝ) 1,|k t|≤M)
    (Bd : ∀t∈Icc (0:ℝ) 1,|j t-k t|≤δ) :
    |integratedJacobi j-integratedJacobi k|≤2*M*δ := by
  unfold integratedJacobi
  rw [←intervalIntegral.integral_sub ((regular_energy_cont J).intervalIntegrable ..)
    ((regular_energy_cont K).intervalIntegrable ..)]
  have F:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
    (C:=2*M*δ) (f:=fun t=>regularEnergy j t-regularEnergy k t) (fun t T=>by
      rw [uIoc_of_le zero_le_one] at T; rw [Real.norm_eq_abs]
      exact density_source_difference J K M0 D0 Bj Bk Bd (Ioc_subset_Icc_self T))
  simpa [Real.norm_eq_abs] using F

theorem cubic_density_zero_value (j : ℝ→ℝ) (t : ℝ) :
    cubicDensity 0 j t= -(t^2*(regularEnergy j t)^2)/8 := by
  unfold cubicDensity discriminant; norm_num <;> ring

theorem cubic_density_source_deviation {j k : ℝ→ℝ} (J : Continuous j) (K : Continuous k)
    {M δ eps : ℝ} (M0 : 0≤M) (D0 : 0≤δ)
    (Bj : ∀t∈Icc (0:ℝ) 1,|j t|≤M) (Bk : ∀t∈Icc (0:ℝ) 1,|k t|≤M)
    (Bd : ∀t∈Icc (0:ℝ) 1,|j t-k t|≤δ) (S : Subcritical eps j)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |cubicDensity eps j t-cubicDensity 0 k t|≤2*M^3*δ+eps^2*M^6/2 := by
  let d:=sqrt (discriminant eps j t)
  let e:=regularEnergy j t
  let f:=regularEnergy k t
  have d0 : 0<d:=sqrt_pos.mpr (S t T)
  have D : d^2=1-eps^2*sourceSquare j t:=sq_sqrt (S t T).le
  have U : d≤1 := by nlinarith only [D,d0,mul_nonneg (sq_nonneg eps) (sourceSquare_nonneg (j:=j) T)]
  have E : |e|≤M^2:=regular_energy_bound M0 Bj T
  have F : |f|≤M^2:=regular_energy_bound M0 Bk T
  have G : |e-f|≤2*M*δ:=density_source_difference J K M0 D0 Bj Bk Bd T
  have B : |e^2-f^2|≤4*M^3*δ := by
    rw [show e^2-f^2=(e-f)*(e+f) by ring,abs_mul]
    have Q : |e+f|≤2*M^2 := (abs_add_le _ _).trans (by linarith only [E,F])
    have R:=mul_le_mul G Q (abs_nonneg _) (by positivity : 0≤2*M*δ)
    nlinarith only [R]
  have A : 0≤1-d:=sub_nonneg.mpr U
  have E0 : 1-d≤eps^2*M^2 := by
    have Q : (1-d)*(1+d)=eps^2*sourceSquare j t:=by nlinarith only [D]
    have C : sourceSquare j t≤M^2 := by
      unfold sourceSquare; have H:=bounded_slope M0 Bj T
      have H2 : (slope j t)^2≤M^2 := by rw [←sq_abs (slope j t)]; exact pow_le_pow_left₀ (abs_nonneg _) H _
      exact (mul_le_of_le_one_left (sq_nonneg _) (ang_range T).2).trans H2
    have R:=mul_le_mul_of_nonneg_left C (sq_nonneg eps)
    nlinarith only [Q,R,mul_nonneg A d0.le]
  have R0 : 1≤1+d:=by linarith only [d0]
  have R1 : 0<2*(1+d)^2:=by positivity
  have R2 : 2≤2*(1+d)^2:=by nlinarith only [d0,sq_nonneg d]
  have R3 : 0≤1/(2*(1+d)^2)-1/8 := by
    apply sub_nonneg.mpr; apply (le_div_iff₀ R1).mpr
    nlinarith only [U,d0,mul_nonneg (sub_nonneg.mpr U) (show 0≤1+d by positivity)]
  have R4 : 1/(2*(1+d)^2)-1/8≤(1-d)/2 := by
    rw [show 1/(2*(1+d)^2)-1/8=(1-d)*(3+d)/(8*(1+d)^2) by field_simp [(by positivity : 1+d≠0)]; ring]
    apply (div_le_iff₀ (by positivity : 0<8*(1+d)^2)).mpr
    have Q : 3+d≤4*(1+d)^2:=by nlinarith only [d0,sq_nonneg d]
    nlinarith only [mul_le_mul_of_nonneg_left Q A]
  have T2 : t^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr T.2) (show 0≤1+t by linarith [T.1])]
  rw [cubic_density_zero_value]
  change |-(t^2*e^2)/(2*(1+d)^2)-(-(t^2*f^2)/8)|≤_
  rw [show -(t^2*e^2)/(2*(1+d)^2)-(-(t^2*f^2)/8)=
      -(t^2*(e^2-f^2))/(2*(1+d)^2)-t^2*f^2*(1/(2*(1+d)^2)-1/8) by
    field_simp [R1.ne',show 1+d≠0 by positivity]; ring]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_pos R1,
    abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg f)),abs_of_nonneg R3]
  have Q1 : t^2*|e^2-f^2|/(2*(1+d)^2)≤2*M^3*δ := by
    apply (div_le_iff₀ R1).mpr
    have R := (mul_le_of_le_one_left (abs_nonneg (e^2-f^2)) T2).trans B
    nlinarith only [R,mul_le_mul_of_nonneg_left R2 (show 0≤2*M^3*δ by positivity)]
  have F2 : f^2≤M^4 := by rw [←sq_abs f,show M^4=(M^2)^2 by ring]; exact pow_le_pow_left₀ (abs_nonneg _) F _
  have Q2 : t^2*f^2*(1/(2*(1+d)^2)-1/8)≤eps^2*M^6/2 := by
    have R := (mul_le_of_le_one_left (sq_nonneg f) T2).trans F2
    have R5 : 1/(2*(1+d)^2)-1/8≤eps^2*M^2/2 := by linarith only [R4,E0]
    nlinarith only [mul_le_mul R R5 R3 (pow_nonneg M0 _)]
  linarith only [Q1,Q2]

theorem integrated_cubic_deviation {j k : ℝ→ℝ} (J : Continuous j) (K : Continuous k)
    {M δ eps : ℝ} (M0 : 0≤M) (D0 : 0≤δ)
    (Bj : ∀t∈Icc (0:ℝ) 1,|j t|≤M) (Bk : ∀t∈Icc (0:ℝ) 1,|k t|≤M)
    (Bd : ∀t∈Icc (0:ℝ) 1,|j t-k t|≤δ) (S : Subcritical eps j) :
    |(∫t in (0:ℝ)..1,cubicDensity eps j t)-(∫t in (0:ℝ)..1,cubicDensity 0 k t)|≤
      2*M^3*δ+eps^2*M^6/2 := by
  have cont (j : ℝ→ℝ) (J : Continuous j) (s : ℝ) : Continuous (cubicDensity s j) := by
    unfold cubicDensity
    exact ((continuous_id.pow 2).mul ((regular_energy_cont J).pow 2)).neg.div
      (((continuous_const.add (continuous_sqrt.comp (discriminant_cont J s))).pow 2).const_mul 2) (by intro t; positivity)
  have A:=cont j J eps
  have B:=cont k K 0
  rw [←intervalIntegral.integral_sub (A.intervalIntegrable ..) (B.intervalIntegrable ..)]
  have F:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
    (C:=2*M^3*δ+eps^2*M^6/2) (f:=fun t=>cubicDensity eps j t-cubicDensity 0 k t) (fun t T=>by
      rw [uIoc_of_le zero_le_one] at T; rw [Real.norm_eq_abs]
      exact cubic_density_source_deviation J K M0 D0 Bj Bk Bd S (Ioc_subset_Icc_self T))
  simpa [Real.norm_eq_abs] using F

#print axioms integrated_source_difference
#print axioms integrated_cubic_deviation
end AdS4CFT3.DiskQES.Nonlinear
