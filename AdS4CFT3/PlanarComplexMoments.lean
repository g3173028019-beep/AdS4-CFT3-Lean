import AdS4CFT3.PlanarComplexLag
import Mathlib.MeasureTheory.Integral.Prod
/-! # Uniform bounded-operator moment kernels in the horizon-resolved coordinates
The inner (radial) integral is a genuine Maxwell flux at v=0; the second
primitive is a genuine Volterra integral, not a finite-dimensional truncation. -/
noncomputable section
namespace AdS4CFT3.Planar.ComplexMode
open Real Complex Filter Set MeasureTheory DC
open scoped Topology
def weight(a v r:ℝ):ℝ:=if v∈Ico (0:ℝ) 1 then -b a*cropZ a (ray v r)/(zeroMode a v^2*normF a v) else 0
def kernel(a:ℝ)(n:ℕ)(Y:Space)(v r:ℝ):ℂ:=(weight a v r:ℂ)*coeff a n v r*lift Y (ray v r)
def inner(a:ℝ)(n:ℕ)(Y:Space)(v:ℝ):=∫r in (0:ℝ)..1,kernel a n Y v r
def outer(a:ℝ)(n:ℕ)(Y:Space)(u:ℝ):=∫v in u..1,inner a n Y v
lemma weight_m(a:ℝ):Measurable (fun p:ℝ×ℝ=>weight a p.1 p.2):=by
  have rc:Continuous (fun p:ℝ×ℝ=>ray p.1 p.2):=by unfold ray;fun_prop
  unfold weight;apply Measurable.ite (measurableSet_Ico.preimage measurable_fst) _ measurable_const
  apply Measurable.div (Measurable.const_mul ((cropC a).measurable.comp rc.measurable) _);unfold zeroMode normF;fun_prop
lemma weight_bound{a:ℝ}(ha:0≤a)(ht:a<3)(v r:ℝ):|weight a v r|≤gain a:=by
  unfold weight;split_ifs with hv
  · have z:=hp ha ht;have zv:=z.trans_le (bound ha hv.2.le);have np:0<normF a v:=(slope_pos ht).trans_le (lower ht hv.1 hv.2.le)
    have cz:0≤cropZ a (ray v r):=z.le.trans (bound ha (clip (ray v r)).property.2)
    have cu:cropZ a (ray v r)≤1:=upper ha (clip (ray v r)).property.1
    have den:h a^2*slope a≤zeroMode a v^2*normF a v:=mul_le_mul ((sq_le_sq₀ z.le zv.le).mpr (bound ha hv.2.le)) (lower ht hv.1 hv.2.le) (slope_pos ht).le (sq_nonneg _)
    rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (bp ha),abs_of_nonneg cz,abs_of_pos (mul_pos (sq_pos_of_pos zv) np)]
    calc _≤b a/(zeroMode a v^2*normF a v):=div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left cu (bp ha)) (mul_pos (sq_pos_of_pos zv) np).le
         _≤_:=div_le_div_of_nonneg_left (bp ha) (mul_pos (sq_pos_of_pos z) (slope_pos ht)) den
  · rw [abs_zero];exact gain_nonnegative ha ht
lemma kernel_m{a:ℝ}(ht:a<3)(n:ℕ)(Y:Space):Measurable (fun p:ℝ×ℝ=>kernel a n Y p.1 p.2):=by
  have rc:Continuous (fun p:ℝ×ℝ=>ray p.1 p.2):=by unfold ray;fun_prop
  exact (((Complex.continuous_ofReal.measurable.comp (weight_m a)).mul (coeff_m ht n)).mul ((liftC Y).measurable.comp rc.measurable))
lemma boundk {a r:ℝ}(ha:0≤a)(ht:a<3)(hr:r∈Ioc (0:ℝ) 1)(n:ℕ)(Y:Space)(v:ℝ):
    ‖kernel a n Y v r‖≤(gain a*‖Y‖)*envelope r:=by
  calc _= |weight a v r| * ‖coeff a n v r‖*‖lift Y (ray v r)‖:=by simp only [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs]
       _≤gain a*envelope r*‖Y‖:=mul_le_mul (mul_le_mul (weight_bound ha ht v r) (coefficient_bound ht hr n v) (norm_nonneg _) (gain_nonnegative ha ht)) (lift_bound Y _) (norm_nonneg _) (mul_nonneg (gain_nonnegative ha ht) (Real.rpow_nonneg hr.1.le _))
       _=_:=by ring
lemma kernel_int{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ)(Y:Space)(v:ℝ):IntervalIntegrable (kernel a n Y v) volume 0 1:=by
  apply (env_int.const_mul (gain a*‖Y‖)).mono_fun' ((kernel_m ht n Y).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [uIoc_of_le zero_le_one]
  exact ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr=>boundk ha ht hr n Y v)
lemma inner_m{a:ℝ}(ht:a<3)(n:ℕ)(Y:Space):Measurable (inner a n Y):=by
  unfold inner;simp_rw [intervalIntegral.integral_of_le zero_le_one];exact (kernel_m ht n Y).stronglyMeasurable.integral_prod_right'.measurable
lemma inner_bound{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ)(Y:Space)(v:ℝ):‖inner a n Y v‖≤(2*gain a)*‖Y‖:=by
  have h:=intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ (fun r hr=>boundk ha ht hr n Y v)) (env_int.const_mul (gain a*‖Y‖))
  rw [intervalIntegral.integral_const_mul,env_total] at h;unfold inner;exact h.trans_eq (by ring)
lemma inner_int{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ)(Y:Space)(u v:ℝ):IntervalIntegrable (inner a n Y) volume u v:=
  bounded_int (inner_m ht n Y) (inner_bound ha ht n Y) u v
lemma outer_bound{a u:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ)(Y:Space)(hu:u∈Icc (0:ℝ) 1):‖outer a n Y u‖≤(2*gain a)*‖Y‖:=by
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=inner a n Y) (a:=u) (b:=1) (fun v _=>inner_bound ha ht n Y v)
  rw [abs_of_nonneg (sub_nonneg.mpr hu.2)] at h;apply h.trans;nlinarith [mul_nonneg (mul_nonneg (by have:=gain_nonnegative ha ht;positivity:0≤2*gain a) (norm_nonneg Y)) hu.1]
def mapOut{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ)(Y:Space):Space:=
  ⟨fun u=>outer a n Y u,(tailC (inner_int ha ht n Y) 1).comp continuous_subtype_val⟩
lemma mapOut_bound{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ)(Y:Space):‖mapOut ha ht n Y‖≤(2*gain a)*‖Y‖:=by
  apply (ContinuousMap.norm_le _ (mul_nonneg (by have:=gain_nonnegative ha ht;positivity) (norm_nonneg Y))).mpr
  intro u;exact outer_bound ha ht n Y u.property
end AdS4CFT3.Planar.ComplexMode
