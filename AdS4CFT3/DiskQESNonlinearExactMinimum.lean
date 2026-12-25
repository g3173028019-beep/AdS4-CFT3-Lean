import AdS4CFT3.DiskQESNonlinearRadialInverse

/-!
# Sharp finite-coupling generalized area minimum for an affine bulk source

The exact time-reflection normal graph area is strictly convex in both
normal derivatives. A radial entropy shape density affine in the
graph height gives a physically specified source functional. Its true
nonlinear stationary solution globally minimizes among anchored
finite-Jacobi-energy graph competitors, including angular derivatives.
The comparison uses the exact area support inequality and integrates
the true radial flux; no expansion in eps is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear
open AnnularRT

def exactRayScore (eps : ℝ) (j h g q : ℝ→ℝ) :=
  (∫t in (0:ℝ)..1,subDensity t (g t) (q t))/eps +
  ∫t in (0:ℝ)..1,j t*h t

def exactMinimum (eps : ℝ) (j : ℝ→ℝ) :=
  exactRayScore eps j (nonlinearShape eps j) (nonlinearSlope eps j) (fun _=>0)

theorem nonlinear_energy_eq {j : ℝ→ℝ} {eps t : ℝ} (T : t∈Icc (0:ℝ) 1) (H : Subcritical eps j) :
    quadratic t (nonlinearSlope eps j t) 0 =
    eps^2*quadratic t (slope j t) 0/discriminant eps j t := by
  have D:=H t T
  unfold nonlinearSlope quadratic
  simp only [zero_pow (by norm_num : 2≠0),mul_zero,add_zero]
  rw [div_pow,sq_sqrt D.le]
  ring

theorem nonlinear_fixed_ray {j : ℝ→ℝ} (J : Continuous j) {eps : ℝ} (H : Subcritical eps j) :
    FixedRay (nonlinearShape eps j) (nonlinearSlope eps j) (fun _=>0) where
  height := nonlinear_shape_cont J H
  gradient := inverse_regular J H
  deriv := fun _ T=>nonlinear_shape_d J H T
  anchor := anchored_shape eps j
  finite := by
    have D : ContinuousOn (fun t=>eps^2*quadratic t (slope j t) 0/discriminant eps j t) (Icc (0:ℝ) 1) :=
      ((jacobi_form_finite J).const_mul _).div (discriminant_cont J eps).continuousOn fun t T=>(H t T).ne'
    exact (D.congr fun t T=>nonlinear_energy_eq T H).intervalIntegrable_of_Icc zero_le_one

theorem exact_area_integrable {g q : ℝ→ℝ} (I : IntervalIntegrable (fun t=>quadratic t (g t) (q t)) volume 0 1) :
    IntervalIntegrable (fun t=>subDensity t (g t) (q t)) volume 0 1 := by
  let Q:=fun t=>quadratic t (g t) (q t)
  have IQ : IntegrableOn Q (uIoc (0:ℝ) 1) := intervalIntegrable_iff.mp I
  have ID : IntegrableOn (fun t=>damped 1 t (Q t)) (uIoc (0:ℝ) 1) := by
    apply IQ.mono'
    · exact ((damped_cont 1).measurable.comp_aemeasurable
        (aemeasurable_id.prodMk IQ.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t T
      rw [uIoc_of_le zero_le_one] at T
      obtain ⟨A,B⟩:=damping_bounds (quadratic_nonneg (Ioc_subset_Icc_self T) (g t) (q t)) 1 t
      rw [Real.norm_eq_abs,abs_of_nonneg A]; exact B
  have E : Set.EqOn (fun t=>damped 1 t (Q t)) (fun t=>subDensity t (g t) (q t)) (uIoo (0:ℝ) 1) := by
    intro t T; rw [uIoo_of_le zero_le_one] at T
    simpa using (area_damped T 1 (g t) (q t)).symm
  exact (intervalIntegrable_iff.mpr ID).congr_uIoo E

theorem linear_work {j h g q : ℝ→ℝ} (J : Continuous j) (H : FixedRay h g q) :
    (∫t in (0:ℝ)..1,j t*h t)=∫t in (0:ℝ)..1,tailSource j t*g t := by
  have C : Continuous (tailSource j):=continuous_iff_continuousAt.mpr fun t=>(tail_d J t).continuousAt
  let prim:=fun t=> -tailSource j t*h t
  have P : ContinuousOn prim (Icc (0:ℝ) 1):=C.neg.continuousOn.mul H.height
  have A : IntervalIntegrable (fun t=>j t*h t) volume 0 1 :=
    (J.continuousOn.mul H.height).intervalIntegrable_of_Icc zero_le_one
  have B : IntervalIntegrable (fun t=>tailSource j t*g t) volume 0 1 :=
    (C.continuousOn.mul H.gradient).intervalIntegrable_of_Icc zero_le_one
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one P (fun t T=>by
    have D : HasDerivAt (fun t=> -tailSource j t) (j t) t := by simpa only [zero_sub,neg_neg] using (tail_d J t).const_sub 0
    exact ((D.fun_mul (H.deriv t T)).congr_deriv (by ring :
      j t*h t+-tailSource j t*g t=j t*h t-tailSource j t*g t))) (A.sub B)
  rw [intervalIntegral.integral_sub A B] at E
  simpa [prim,tailSource,H.anchor,sub_eq_zero] using E

theorem gap_exact {j h g q : ℝ→ℝ} (J : Continuous j) (W : FixedRay h g q)
    {eps : ℝ} (L : 0<eps) (H : Subcritical eps j) :
    exactRayScore eps j h g q-exactMinimum eps j =
      (∫t in (0:ℝ)..1,
        (subDensity t (g t) (q t)-subDensity t (nonlinearSlope eps j t) 0-
          flux t (nonlinearSlope eps j t)*(g t-nonlinearSlope eps j t)))/eps := by
  let b:=nonlinearSlope eps j
  let p:=fun t=>tailSource j t
  have W0:=nonlinear_fixed_ray J H
  have I := exact_area_integrable W.finite
  have I0:= exact_area_integrable W0.finite
  have C : Continuous p:=continuous_iff_continuousAt.mpr fun t=>(tail_d J t).continuousAt
  have E : IntervalIntegrable (fun t=>p t*g t) volume 0 1 :=
    (C.continuousOn.mul W.gradient).intervalIntegrable_of_Icc zero_le_one
  have E0 : IntervalIntegrable (fun t=>p t*b t) volume 0 1 :=
    (C.continuousOn.mul W0.gradient).intervalIntegrable_of_Icc zero_le_one
  have A : EqOn (fun t=>subDensity t (g t) (q t)-subDensity t (b t) 0-
        flux t (b t)*(g t-b t))
      (fun t=>subDensity t (g t) (q t)-subDensity t (b t) 0+
        eps*(p t*g t-p t*b t)) (uIoo (0:ℝ) 1) := by
    intro t T; rw [uIoo_of_le zero_le_one] at T
    change _-flux t (nonlinearSlope eps j t)*_=_; rw [physical_current T H]; unfold p; ring
  rw [intervalIntegral.integral_congr_uIoo A]
  rw [intervalIntegral.integral_add (I.sub I0) ((E.sub E0).const_mul eps),intervalIntegral.integral_sub I I0,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub E E0]
  unfold exactMinimum exactRayScore
  rw [linear_work J W,linear_work J W0]; unfold b p
  field_simp [L.ne'] <;> ring

theorem exact_minimizes {j h g q : ℝ→ℝ} (J : Continuous j) (W : FixedRay h g q)
    {eps : ℝ} (L : 0<eps) (H : Subcritical eps j) :
    exactMinimum eps j≤exactRayScore eps j h g q := by
  apply sub_nonneg.mp; rw [gap_exact J W L H]
  apply div_nonneg _ L.le
  apply intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
  exact tangent_gap T _ _ _

def exactCapScore (eps : ℝ) (j : ℝ→ℝ) (h g q : ℝ→ℝ→ℝ) :=
  ∫φ in (0:ℝ)..2*π,exactRayScore eps j (h φ) (g φ) (q φ)

theorem nonlinear_all_angles_minimum {j : ℝ→ℝ} (J : Continuous j) {eps : ℝ} (L : 0<eps)
    (H : Subcritical eps j) {h g q : ℝ→ℝ→ℝ}
    (W : ∀φ∈Icc (0:ℝ) (2*π),FixedRay (h φ) (g φ) (q φ))
    (I : IntervalIntegrable (fun φ=>exactRayScore eps j (h φ) (g φ) (q φ)) volume 0 (2*π)) :
    2*π*exactMinimum eps j≤exactCapScore eps j h g q := by
  have F:=intervalIntegral.integral_mono_on (f:=fun _=>exactMinimum eps j)
    (a:=(0:ℝ)) (b:=2*π) (by positivity) intervalIntegrable_const I
    (fun φ T=>exact_minimizes J (W φ T) L H)
  simpa [exactCapScore,smul_eq_mul] using F

#print axioms gap_exact
#print axioms nonlinear_all_angles_minimum
end AdS4CFT3.DiskQES.Nonlinear
