import AdS4CFT3.PlanarPhase
/-! # A bounded small-frequency Volterra kernel despite the blackening horizon
Reduction by the exact positive static zero mode is essential. Its nonzero
horizon value and the factor (1−u) in the inner integral cancel the singular
1/f in the outer integral before taking the operator norm. -/
noncomputable section
namespace AdS4CFT3.Planar.DC
open Real Complex Filter Set MeasureTheory
open scoped Topology
def cropZ(a t:ℝ):=zeroMode a (clip t:ℝ)
def integrand(a ω:ℝ)(Y:Space)(t:ℝ):ℂ:=phase a ω t*(cropZ a t:ℂ)*(-(b a:ℂ))*lift Y t
def tail(a ω:ℝ)(Y:Space)(u:ℝ):=∫t in u..1,integrand a ω Y t
def gain(a:ℝ):=b a/(h a^2*min 1 (3-a))
def Vsource(a ω:ℝ)(Y:Space)(u:ℝ):ℂ:=if u∈Ico (0:ℝ) 1 then
  (phase a ω u)⁻¹*tail a ω Y u/((zeroMode a u^2*f a u:ℝ):ℂ) else 0
lemma cropC(a:ℝ):Continuous (cropZ a):=(show Continuous (zeroMode a) by unfold zeroMode;fun_prop).comp (continuous_subtype_val.comp clipC)
lemma integrand_m {a:ℝ}(ha:a<3)(ω:ℝ)(Y:Space):Measurable (integrand a ω Y):=
  (((phase_meas ha ω).mul ((cropC a).ofReal.measurable)).mul measurable_const).mul (liftC Y).measurable
lemma integrand_bound {a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space)(u:ℝ):‖integrand a ω Y u‖≤b a*‖Y‖:=by
  have pos:0≤cropZ a u:=(hp ha ht).le.trans (bound ha (clip u).property.2)
  have cc:cropZ a u≤1:=upper ha (clip u).property.1
  simp only [integrand,norm_mul,phase_norm,one_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos,abs_of_nonneg (bp ha)]
  exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_right cc (bp ha)) (lift_bound Y u) (norm_nonneg _) (bp ha)
lemma int_int {a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space)(x z:ℝ):IntervalIntegrable (integrand a ω Y) volume x z:=
  bounded_int (integrand_m ht ω Y) (integrand_bound ha ht ω Y) x z
lemma tail_cont{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space):Continuous (tail a ω Y):=tailC (int_int ha ht ω Y) 1
lemma tail_bound{a t:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space)(h1:t≤1):‖tail a ω Y t‖≤b a*‖Y‖*(1-t):=by
  simpa only [tail,abs_of_nonneg (sub_nonneg.mpr h1)] using intervalIntegral.norm_integral_le_of_norm_le_const (f:=integrand a ω Y) (a:=t) (b:=1) (fun v _=>integrand_bound ha ht ω Y v)
lemma gain_nonnegative{a:ℝ}(ha:0≤a)(ht:a<3):0≤gain a:=div_nonneg (bp ha) (mul_nonneg (sq_nonneg _) (le_min zero_le_one (sub_nonneg.mpr ht.le)))
lemma source_bound{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space)(u:ℝ):‖Vsource a ω Y u‖≤gain a*‖Y‖:=by
  unfold Vsource;split_ifs with u0
  · have z:=hp ha ht;have zr:=z.trans_le (bound ha u0.2.le);have fp:=positive ht u0.1 u0.2
    have m:0<min 1 (3-a):=lt_min zero_lt_one (sub_pos.mpr ht)
    have hv:0<1-u:=sub_pos.mpr u0.2
    have d:h a^2*min 1 (3-a)≤zeroMode a u^2*normF a u:=
      mul_le_mul (by exact (sq_le_sq₀ z.le zr.le).2 (bound ha u0.2.le)) (lower ht u0.1 u0.2.le) m.le (sq_nonneg _)
    have den:(h a^2*min 1 (3-a))*(1-u)≤zeroMode a u^2*f a u:=by
      rw [fac]
      calc _≤(zeroMode a u^2*normF a u)*(1-u):=mul_le_mul_of_nonneg_right d hv.le
           _=_:=by ring
    simp only [norm_div,norm_mul,norm_inv,phase_norm,inv_one,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (sq_pos_of_pos zr) fp)]
    rw [abs_of_nonneg (sq_nonneg _),abs_of_pos fp]
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos zr) fp)).2
    calc ‖tail a ω Y u‖≤b a*‖Y‖*(1-u):=tail_bound ha ht ω Y u0.2.le
         _=(gain a*‖Y‖)*((h a^2*min 1 (3-a))*(1-u)):=by unfold gain;field_simp [z.ne',m.ne'] <;> ring
         _≤_:=mul_le_mul_of_nonneg_left den (mul_nonneg (gain_nonnegative ha ht) (norm_nonneg _))
  · simp only [norm_zero];exact mul_nonneg (gain_nonnegative ha ht) (norm_nonneg _)
lemma source_m {a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space):Measurable (Vsource a ω Y):=by
  have z:Continuous (fun u:ℝ=>((zeroMode a u^2*f a u:ℝ):ℂ)):=by unfold zeroMode f;fun_prop
  exact Measurable.ite measurableSet_Ico (((phase_meas ht ω).inv.mul (tail_cont ha ht ω Y).measurable).div z.measurable) measurable_const
lemma src_int {a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space)(x z:ℝ):IntervalIntegrable (Vsource a ω Y) volume x z:=
  bounded_int (source_m ha ht ω Y) (source_bound ha ht ω Y) x z
def V(a ω:ℝ)(Y:Space)(u:ℝ):=∫t in u..1,Vsource a ω Y t
lemma VC{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space):Continuous (V a ω Y):=tailC (src_int ha ht ω Y) 1
lemma Vnorm{a u:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space)(uu:u∈Icc (0:ℝ) 1):
    ‖V a ω Y u‖≤gain a*‖Y‖:=by
  have b:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=Vsource a ω Y) (a:=u) (b:=1) (fun t _=>source_bound ha ht ω Y t)
  rw [abs_of_nonneg (sub_nonneg.mpr uu.2)] at b
  exact b.trans (by nlinarith [mul_nonneg (mul_nonneg (gain_nonnegative ha ht) (norm_nonneg Y)) uu.1])
end AdS4CFT3.Planar.DC
