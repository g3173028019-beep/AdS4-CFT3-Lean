import AdS4CFT3.DiskQESAngularModeMaximumPrinciple

/-!
# Frequency-uniform physical UV-cubic bound for angular responses

For a family of continuous compact-interior radial Fourier
sources supported away from the rim t<a, use the literal
barrier C t³. Its Jacobi residual is
−C[6t+n²w t³]≤−C n² t.
With C=‖j‖∞/(a n²), this dominates the true source on its
support, and outside it the source is zero. The actual
closed-chart comparison principle gives |u_n(t)|≤C t³
uniformly in n≥1, including the dipole. This both controls
the genuine physical UV anchoring and enables summing
infinitely many Fourier modes under a common support gap.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk AnnularRT

theorem cubic_barrier_deriv (c x : ℝ):
    HasDerivAt (fun t:ℝ=>c*t^3) (3*c*x^2) x := by
  apply (((hasDerivAt_id' x).fun_pow 3).const_mul c).congr_deriv;ring

theorem subtract_cubic_barrier_C2 {u : ℝ→ℝ} (U : radialC2 u) (c : ℝ):
    radialC2 (fun t=>u t-c*t^3) := by
  intro t T
  refine ⟨((U t T).1.hasDerivAt.fun_sub (cubic_barrier_deriv c t)).differentiableAt,?_⟩
  have D:DifferentiableAt ℝ (fun x=>deriv u x-3*c*x^2) t:=by
    apply (U t T).2.sub
    fun_prop
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  exact ((U x X).1.hasDerivAt.fun_sub (cubic_barrier_deriv c x)).deriv

theorem subtract_cubic_barrier_equation {n : ℕ} {j u : ℝ→ℝ} (S : MixedModeResponse n j u) (c : ℝ):
    MixedModeResponse n (fun t=>j t+c*(6*t+(n:ℝ)^2*angularWeight t*t^3)) (fun t=>u t-c*t^3) := by
  refine ⟨subtract_cubic_barrier_C2 S.jets c,?_⟩
  intro t T
  have D:HasDerivAt (fun x:ℝ=>3*c*(1-x^2)) (-6*c*t) t:=by
    apply ((((hasDerivAt_id' t).fun_pow 2).const_sub 1).const_mul (3*c)).congr_deriv;ring
  have H:HasDerivAt (fun x=>radialWeight x*deriv u x-3*c*(1-x^2))
      ((n:ℝ)^2*angularWeight t*u t+j t-(-6*c*t)) t:=
    (S.equation t T).fun_sub D
  have F:HasDerivAt (fun x=>radialWeight x*deriv u x-3*c*(1-x^2))
      ((n:ℝ)^2*angularWeight t*(u t-c*t^3)+(j t+c*(6*t+(n:ℝ)^2*angularWeight t*t^3))) t:=H.congr_deriv (by ring)
  apply F.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  rw [((S.jets x X).1.hasDerivAt.fun_sub (cubic_barrier_deriv c x)).deriv]
  unfold radialWeight ang
  field_simp [X.1.ne'] <;>ring

theorem cubic_barrier_force_nonneg {n : ℕ} (N : 0<n) {j : ℝ→ℝ} {a C : ℝ}
    (A : 0<a) (C0 : 0≤C) (J : ∀t∈Icc (0:ℝ) 1,|j t|≤C)
    (Z : ∀t∈Ioo (0:ℝ) a,j t=0):
    ∀t∈Ioo (0:ℝ) 1,0≤j t+(C/(a*(n:ℝ)^2))*(6*t+(n:ℝ)^2*angularWeight t*t^3) := by
  intro t T
  let c:=C/(a*(n:ℝ)^2)
  have N0:0<(n:ℝ):=by exact_mod_cast N
  have c0:0≤c:=div_nonneg C0 (mul_nonneg A.le (sq_nonneg _))
  have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  by_cases E:t<a
  · rw [Z t ⟨T.1,E⟩]
    change 0≤0+c*(6*t+(n:ℝ)^2*angularWeight t*t^3)
    have V:0≤(n:ℝ)^2*angularWeight t*t^3:=mul_nonneg (mul_nonneg (sq_nonneg _) W.le) (pow_nonneg T.1.le _)
    exact add_nonneg le_rfl (mul_nonneg c0 (add_nonneg (mul_nonneg (by norm_num) T.1.le) V))
  · have P:t≤angularWeight t*t^3:=by
      unfold angularWeight ang
      have D:0<t^2*(1-t^2):=mul_pos (sq_pos_of_pos T.1) (gap T.1.le T.2)
      rw [show 1/(t^2*(1-t^2))*t^3=t^3/(t^2*(1-t^2)) by ring]
      apply (le_div_iff₀ D).mpr
      nlinarith only [pow_nonneg T.1.le 5]
    have B:a≤t:=le_of_not_gt E
    have F:a≤angularWeight t*t^3:=B.trans P
    have L:(n:ℝ)^2*a≤(n:ℝ)^2*angularWeight t*t^3:=by
      convert mul_le_mul_of_nonneg_left F (sq_nonneg (n:ℝ)) using 1 <;>ring
    have M:=mul_le_mul_of_nonneg_left L c0
    have Q:c*((n:ℝ)^2*a)=C:=by unfold c;field_simp [A.ne',N0.ne']
    rw [Q] at M
    have J0:=((abs_le.mp (J t (Ioo_subset_Icc_self T))).1)
    have U:0≤c*(6*t):=mul_nonneg c0 (mul_nonneg (by norm_num) T.1.le)
    change 0≤j t+c*(6*t+(n:ℝ)^2*angularWeight t*t^3)
    nlinarith only [M,J0,U]

theorem positive_mode_cubic_barrier_bound {n : ℕ} (N : 0<n) {j u : ℝ→ℝ}
    (S : MixedPhysicalModeResponse n j u) (U0 : u 0=0) (U1 : u 1=0)
    {a C : ℝ} (A : 0<a) (C0 : 0≤C) (J : ∀t∈Icc (0:ℝ) 1,|j t|≤C)
    (Z : ∀t∈Ioo (0:ℝ) a,j t=0):
    ∀t∈Icc (0:ℝ) 1,|u t|≤(C/(a*(n:ℝ)^2))*t^3 := by
  let c:=C/(a*(n:ℝ)^2)
  have c0:0≤c:=by unfold c;positivity
  have T1:∀t∈Icc (0:ℝ) 1,u t-c*t^3≤0:=by
    apply positive_mode_maximum_principle N (subtract_cubic_barrier_equation S.equation c)
      (S.heightCont.sub ((continuous_const.mul (continuous_id.pow 3)).continuousOn)) _ _
      (cubic_barrier_force_nonneg N A C0 J Z)
    · simp [U0]
    · simpa [U1] using c0
  have T2:∀t∈Icc (0:ℝ) 1,-u t-c*t^3≤0:=by
    have P:=mixed_physical_neg S
    apply positive_mode_maximum_principle N (subtract_cubic_barrier_equation P.equation c)
      (P.heightCont.sub ((continuous_const.mul (continuous_id.pow 3)).continuousOn)) _ _
      (cubic_barrier_force_nonneg N A C0 (fun t T=>by simpa using J t T) (fun t T=>by simp [Z t T]))
    · simp [U0]
    · simpa [U1] using c0
  intro t T
  rw [abs_le]
  exact ⟨by linarith only [T2 t T],by linarith only [T1 t T]⟩

theorem actual_positive_mode_uniform_cubic_decay {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {a C : ℝ} (A : 0<a) (C0 : 0≤C) (B : ∀t∈Icc (0:ℝ) 1,|j t|≤C)
    (Z : ∀t∈Ioo (0:ℝ) a,j t=0):
    ∀t∈Icc (0:ℝ) 1,|positiveLeadingResponse n j t|≤(C/(a*(n:ℝ)^2))*t^3 :=
  positive_mode_cubic_barrier_bound N (actual_positive_leading_mode N J).physical
    (actual_positive_response_endpoints N j).1 (actual_positive_response_endpoints N j).2 A C0 B Z

#print axioms subtract_cubic_barrier_equation
#print axioms actual_positive_mode_uniform_cubic_decay
end AdS4CFT3.DiskQES.Angular
