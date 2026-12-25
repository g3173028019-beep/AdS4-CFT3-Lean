import AdS4CFT3.ThermalBFCore

/-! Absolutely integrable difference of zero-balanced radial kernels.
A single dominator controls the actual radial cutoff and, independently,
a beta-function regulator used only to evaluate its limiting constant. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def bfNumer (b:ℂ)(y:ℝ):ℂ:=posPower (-b) (1+y)-posPower (-1) (1+y)
def bfDiff (b:ℂ)(y:ℝ):ℂ:=bfNumer b y/(y:ℂ)
def bfConstant (b:ℂ):ℂ:=∫y in Ioi (0:ℝ),bfDiff b y
def bfDamped (a:ℂ)(u:ℝ)(b:ℂ)(y:ℝ):ℂ:=posPower a (y/(y+u))*bfDiff b y
lemma bfDiff_meas (b:ℂ):Measurable (bfDiff b):=by
  unfold bfDiff bfNumer
  exact (((posPower_meas _).comp (measurable_const.add measurable_id)).sub ((posPower_meas _).comp (measurable_const.add measurable_id))).div Complex.continuous_ofReal.measurable
lemma bfDiff_low (b:ℂ):IntegrableOn (bfDiff b) (Ioc (0:ℝ) 1):=by
  let f:=bfNumer b
  have P (c:ℂ)(x:ℝ)(X:0≤x):DifferentiableAt ℝ (fun y:ℝ=>posPower c (1+y)) x:=
    (posPower_deriv c (by linarith:0<1+x)).differentiableAt.comp x (((hasDerivAt_id' x).const_add 1).differentiableAt)
  have F (x:ℝ)(X:0≤x):DifferentiableAt ℝ f x:=(P (-b) _ X).sub (P (-1) _ X)
  have C:ContinuousOn (dslope f 0) (Icc (0:ℝ) 1):=by
    intro x X;by_cases E:x=0
    · subst x;exact (continuousAt_dslope_same.mpr (F 0 le_rfl)).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne E).mpr (F x X.1).continuousAt).continuousWithinAt
  apply (C.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
  intro y Y;have Z:f 0=0:=by simp [f,bfNumer]
  rw[dslope_of_ne f Y.1.ne',_root_.slope,sub_zero,vsub_eq_sub,Z,sub_zero,Complex.real_smul,Complex.ofReal_inv];unfold bfDiff;ring
lemma bfDiff_upper {b:ℂ}(B:0<b.re){y:ℝ}(Y:1<y):‖bfDiff b y‖≤y^(-b.re-1)+y^((-1:ℝ)-1):=by
  have T:0<y:=zero_lt_one.trans Y;have Z:0<1+y:=by linarith
  rw[bfDiff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos T]
  have W(c:ℝ)(C:c≤0):(1+y)^c≤y^c:=Real.rpow_le_rpow_of_nonpos T (by linarith) C
  have V:=norm_sub_le (posPower (-b) (1+y)) (posPower (-1) (1+y))
  rw[posPower_norm _ Z,posPower_norm _ Z,Complex.neg_re,Complex.neg_re,Complex.one_re] at V
  apply (div_le_div_of_nonneg_right (V.trans (add_le_add (W _ (by linarith)) (W _ (by norm_num)))) T.le).trans_eq
  rw[Real.rpow_sub T,Real.rpow_sub T,Real.rpow_one];ring
theorem bfDiff_integrable {b:ℂ}(B:0<b.re):IntegrableOn (bfDiff b) (Ioi 0):=by
  have A:IntegrableOn (fun y:ℝ=>y^(-b.re-1)) (Ioi (1:ℝ)):=integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have T:IntegrableOn (fun y:ℝ=>y^((-1:ℝ)-1)) (Ioi (1:ℝ)):=integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have H:IntegrableOn (bfDiff b) (Ioi (1:ℝ)):= (A.add T).mono' (bfDiff_meas b).aestronglyMeasurable (ae_restrict_mem measurableSet_Ioi |>.mono fun y Y=>bfDiff_upper B Y)
  apply ((bfDiff_low b).union H).mono_set;intro y Y;by_cases R:y≤1;exact Or.inl ⟨Y,R⟩;exact Or.inr (lt_of_not_ge R)
lemma bf_damped_bound {a:ℂ}(A:0≤a.re){u y:ℝ}(U:0≤u)(Y:0<y)(b:ℂ):
    ‖bfDamped a u b y‖≤‖bfDiff b y‖:=by
  have V:0<y+u:=by linarith
  rw[bfDamped,norm_mul,posPower_norm _ (div_pos Y V)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (div_nonneg Y.le V.le) ((div_le_one V).mpr (by linarith)) A)
theorem bf_damping_limit {a:ℝ→ℂ}{u:ℝ→ℝ}{b:ℂ}(B:0<b.re)
    (H:∀t:ℝ,0<t→0≤(a t).re ∧ 0≤u t)
    (P:∀y:ℝ,0<y→Tendsto (fun t:ℝ=>posPower (a t) (y/(y+u t))) (𝓝[>]0) (𝓝 1)):
    Tendsto (fun t:ℝ=>∫y in Ioi (0:ℝ),bfDamped (a t) (u t) b y) (𝓝[>]0) (𝓝 (bfConstant b)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun y=>‖bfDiff b y‖) _ _ (bfDiff_integrable B).norm
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y Y
    simpa only[bfDamped,one_mul] using (P y Y).mul_const (bfDiff b y)
  · exact Eventually.of_forall (fun t=>(((posPower_meas _).comp (measurable_id.div (measurable_id.add_const _))).mul (bfDiff_meas b)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with t T
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y Y using bf_damped_bound (H t T).1 (H t T).2 Y b
theorem bf_change_second {a b:ℂ}(A:0<a.re)(B:0<b.re):
    Tendsto (fun u:ℝ=>eulerMode a b 0 u-eulerMode a 1 0 u) (𝓝[>]0) (𝓝 (bfConstant b)):=by
  have L(y:ℝ)(Y:0<y):Tendsto (fun u:ℝ=>posPower a (y/(y+u))) (𝓝[>]0) (𝓝 1):=by
    have Q:ContinuousAt (fun u:ℝ=>y/(y+u)) 0:=by fun_prop (disch:=simpa using Y.ne')
    have E:y/(y+0)=1:=by simp [Y.ne']
    have V:=((posPower_deriv a zero_lt_one).continuousAt.comp_of_eq Q E).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
    simpa only[Function.comp_def,E,posPower_at_one] using V
  apply (bf_damping_limit (a:=fun _=>a) (u:=id) B (fun t T=>⟨A.le,T.le⟩) L).congr'
  filter_upwards [self_mem_nhdsWithin] with u U;have P:0<u:=U
  rw[bfEuler_core a b P,bfEuler_core a 1 P,←integral_sub (bfCore_int A B P) (bfCore_int A (by norm_num) P)]
  apply setIntegral_congr_fun measurableSet_Ioi;intro y Y;unfold bfDamped bfCore bfDiff bfNumer;simp only[id_eq];ring
#print axioms bf_change_second
end
end AdS4CFT3.Scalar.Thermal
