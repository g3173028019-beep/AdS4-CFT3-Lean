import AdS4CFT3.DiskQESNonlinearOptimizedExpansion

/-!
# Fourth variation of the actual general-angle spatial disk area

For arbitrary nonradial normal jets p=∂ₜh and q=∂φh, the embedded
Gram determinant is 1+ε²K with K=a p²+q²/a. Rationalize the exact
density twice: its quadratic-subtracted quartic response is dominated
by K²/(8t²) throughout the hemisphere. This proves the true quartic
limit after depth integration whenever that measured density and the
Jacobi energy are integrable. No matter entropy or optimized
higher-order QES shape is assumed in this result.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES

def quartic (t p q : ℝ) := K t p q^2/(8*t^2)
def quarticArea (g q : ℝ→ℝ) := ∫t in (0:ℝ)..1,quartic t (g t) (q t)
def dampedQuartic (eps t u v : ℝ) :=
  -4*v/(1+sqrt (1+2*eps^2*t^2*u))^2

theorem quartic_nonneg {t : ℝ} (p q : ℝ) : 0≤quartic t p q := by unfold quartic; positivity

theorem exact_quartic_difference {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q eps : ℝ) :
    subDensity t (eps*p) (eps*q)-eps^2*quadratic t p q=
      eps^4*dampedQuartic eps t (quadratic t p q) (quartic t p q) := by
  let d:=gramRoot t (eps*p) (eps*q)
  have A : 0<d:=root_pos T _ _
  have B : K t (eps*p) (eps*q)=eps^2*K t p q:=by unfold K; ring
  have E : d^2=1+eps^2*K t p q:=by unfold d; rw [root_sq T,B]
  have D : sqrt (1+2*eps^2*t^2*quadratic t p q)=d := by
    unfold d gramRoot; rw [B,jacobi_polar T]; congr 1; ring
  rw [exact_second_difference T]
  unfold dampedQuartic quartic
  rw [D,show quadratic t p q=K t p q/(2*t^2) from (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ)≠0) (pow_ne_zero _ T.1.ne'))).mpr (by rw [mul_comm]; exact (jacobi_polar T p q).symm)]
  change eps^2*K t p q/(t^2*(1+d))-eps^2*(K t p q/(2*t^2))=
    eps^4*(-4*(K t p q^2/(8*t^2))/(1+d)^2)
  field_simp [T.1.ne',(by positivity : 1+d≠0)]
  linear_combination -8*eps^2*K t p q*E

theorem damped_quartic_cont (eps : ℝ) :
    Continuous (fun z:ℝ×ℝ×ℝ=>dampedQuartic eps z.1 z.2.1 z.2.2) := by
  have C : Continuous (fun z:ℝ×ℝ×ℝ=>sqrt (1+2*eps^2*z.1^2*z.2.1)) := by fun_prop
  unfold dampedQuartic
  exact ((continuous_snd.comp continuous_snd).const_mul (-4)).div ((continuous_const.add C).pow 2) (by intro z; exact pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _))))

theorem damped_quartic_bound {u v : ℝ} (U : 0≤u) (V : 0≤v) (eps t : ℝ) :
    ‖dampedQuartic eps t u v‖≤v := by
  have D : 1≤sqrt (1+2*eps^2*t^2*u) := by
    calc (1:ℝ)=sqrt 1:=sqrt_one.symm
       _≤sqrt (1+2*eps^2*t^2*u):=sqrt_le_sqrt (by have B:=mul_nonneg (by positivity : 0≤2*eps^2*t^2) U; linarith)
  have E : 0<(1+sqrt (1+2*eps^2*t^2*u))^2:=by positivity
  unfold dampedQuartic; rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_neg (by norm_num : (-4:ℝ)<0),abs_of_nonneg V,abs_of_pos E]
  apply (div_le_iff₀ E).mpr; nlinarith only [mul_nonneg V (show 0≤(1+sqrt (1+2*eps^2*t^2*u))^2-4 by nlinarith only [D,sq_nonneg (sqrt (1+2*eps^2*t^2*u)-1)])]

theorem damped_quartic_zero (t u v : ℝ) : dampedQuartic 0 t u v= -v := by
  unfold dampedQuartic; norm_num <;> ring

theorem integrated_fourth_limit {g q : ℝ→ℝ}
    (I : IntervalIntegrable (fun t=>quadratic t (g t) (q t)) volume 0 1)
    (J : IntervalIntegrable (fun t=>quartic t (g t) (q t)) volume 0 1) :
    Tendsto (fun eps:ℝ=>(relArea g q eps-eps^2*jacobiArea g q)/eps^4)
      (𝓝[≠] (0:ℝ)) (𝓝 (-quarticArea g q)) := by
  let Q:=fun t=>quadratic t (g t) (q t)
  let P:=fun t=>quartic t (g t) (q t)
  let F:=fun eps t=>dampedQuartic eps t (Q t) (P t)
  have H : Tendsto (fun eps:ℝ=>∫t in (0:ℝ)..1,F eps t) (𝓝 (0:ℝ)) (𝓝 (∫t in (0:ℝ)..1, -P t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F:=F) P
    · apply Eventually.of_forall; intro eps
      have M : AEMeasurable Q (volume.restrict (uIoc (0:ℝ) 1)) := (intervalIntegrable_iff.mp I).aestronglyMeasurable.aemeasurable
      have N : AEMeasurable P (volume.restrict (uIoc (0:ℝ) 1)) := (intervalIntegrable_iff.mp J).aestronglyMeasurable.aemeasurable
      exact ((damped_quartic_cont eps).measurable.comp_aemeasurable (aemeasurable_id.prodMk (M.prodMk N))).aestronglyMeasurable
    · apply Eventually.of_forall; intro eps; apply ae_of_all; intro t T
      rw [uIoc_of_le zero_le_one] at T
      exact damped_quartic_bound (quadratic_nonneg (Ioc_subset_Icc_self T) _ _) (quartic_nonneg _ _) eps t
    · exact J
    · apply ae_of_all; intro t _
      have C0 : Continuous (fun eps:ℝ=>sqrt (1+2*eps^2*t^2*Q t)):=by fun_prop
      have C : Continuous (fun eps:ℝ=>F eps t) := continuous_const.div ((continuous_const.add C0).pow 2) (by intro eps; exact pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _))))
      have L:=C.continuousAt.tendsto (x:=(0:ℝ))
      change Tendsto (fun eps:ℝ=>F eps t) _ (𝓝 (F 0 t)) at L
      rw [show F 0 t= -P t from damped_quartic_zero _ _ _] at L; exact L
  rw [intervalIntegral.integral_neg] at H
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with eps E
  have nz : eps≠0:=by simpa using E
  have I0 : IntervalIntegrable (fun t=>quadratic t (eps*g t) (eps*q t)) volume 0 1 := by
    apply (I.const_mul (eps^2)).congr_uIoo
    intro t T; change eps^2*quadratic t (g t) (q t)=quadratic t (eps*g t) (eps*q t); unfold quadratic; ring
  have I1:=Nonlinear.exact_area_integrable I0
  have D : relArea g q eps-eps^2*jacobiArea g q=eps^4*(∫t in (0:ℝ)..1,F eps t) := by
    unfold relArea jacobiArea
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub I1 (I.const_mul _),
      ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo
    intro t T; rw [uIoo_of_le zero_le_one] at T; exact exact_quartic_difference T _ _ _
  rw [D]; field_simp [nz]

#print axioms exact_quartic_difference
#print axioms integrated_fourth_limit
end AdS4CFT3.DiskQES
