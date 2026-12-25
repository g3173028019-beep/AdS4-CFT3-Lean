import AdS4CFT3.HorizonRNJointGreen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # An ingoing inverse valid across zero frequency in the shear sector
Integrate the real EF shear equation once, retaining the radial derivative
as unknown. The potentially singular divided horizon tail is a bounded
ray average. Exponential weighting makes the second primitive arbitrarily
small without truncating the bulk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro
abbrev X:=DC.Space
abbrev EndR:=X→L[ℂ]X
def weight(l u v:ℝ):ℂ:=(Real.exp (l*(u-v)):ℝ)
def integrand(l:ℝ)(Y:X)(u v:ℝ):=weight l u v*DC.lift Y v
def avg(l:ℝ)(Y:X)(u:ℝ):=∫r in (0:ℝ)..1,integrand l Y u (ComplexMode.ray u r)
def tail(l:ℝ)(Y:X)(u:ℝ):=∫v in u..1,integrand l Y u v
lemma intC(l:ℝ)(Y:X):Continuous (fun p:ℝ × ℝ=>integrand l Y p.1 p.2):=by
 unfold integrand weight;exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_snd)))).mul ((DC.liftC Y).comp continuous_snd)
lemma avC(l:ℝ)(Y:X):Continuous (avg l Y):=by
 have r:Continuous (fun p:ℝ × ℝ=>(p.1,ComplexMode.ray p.1 p.2)):=by unfold ComplexMode.ray;fun_prop
 have h:Continuous ((fun u r:ℝ=>integrand l Y u (ComplexMode.ray u r)).uncurry):=by
   change Continuous ((fun p:ℝ × ℝ=>integrand l Y p.1 p.2) ∘ (fun p:ℝ × ℝ=>(p.1,ComplexMode.ray p.1 p.2)))
   exact (intC l Y).comp r
 unfold avg
 exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) h 0 1
lemma tailE(l:ℝ)(Y:X)(u:ℝ):tail l Y u=(1-(u:ℂ))*avg l Y u:=by
 have e:=ComplexMode.affine_change u (integrand l Y u);push_cast at e;exact e.symm
lemma avB{l u:ℝ}(hl:0<l)(Y:X)(hu:u∈Icc (0:ℝ) 1):‖avg l Y u‖≤‖Y‖:=by
 have h:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun r:ℝ=>integrand l Y u (ComplexMode.ray u r)) (a:=0) (b:=1) (C:=‖Y‖) (fun r hr=>by
   rw[uIoc_of_le zero_le_one] at hr
   have lb:u≤ComplexMode.ray u r:=by unfold ComplexMode.ray;nlinarith[mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hr.2)]
   unfold integrand weight;rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
   exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr lb))) (DC.lift_bound Y _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
 simpa only[avg,sub_zero,abs_one,mul_one] using h
lemma ivC(l u:ℝ)(Y:X):Continuous (integrand l Y u):=by
 unfold integrand weight;exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).mul (DC.liftC Y)
lemma tailB{l u:ℝ}(hl:0<l)(Y:X)(hu:u∈Icc (0:ℝ) 1):‖tail l Y u‖≤(1/l)*‖Y‖:=by
 let G:=fun v:ℝ=>Real.exp (l*(u-v))
 have gc:Continuous G:=by unfold G;fun_prop
 have int:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hu.2 (f:=integrand l Y u) (g:=fun v=>G v*‖Y‖)
   (ae_of_all _ fun v _=>by unfold integrand weight;rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le];exact mul_le_mul_of_nonneg_left (DC.lift_bound Y v) (Real.exp_pos _).le)
   ((gc.intervalIntegrable ..).mul_const (‖Y‖))
 have df(v:ℝ):HasDerivAt (fun t:ℝ=> -(G t)/l) (G v) v:=by
   apply (((((hasDerivAt_const v u).fun_sub (hasDerivAt_id' v)).const_mul l).exp.fun_neg).div_const l).congr_deriv
   unfold G;field_simp[hl.ne'] <;> ring
 have iv:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=u) (b:=1) (fun t _=>df t) (gc.intervalIntegrable ..)
 rw[intervalIntegral.integral_mul_const,iv] at int
 apply int.trans;apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
 have gu:G u=1:=by simp[G]
 rw[gu];have h:=Real.exp_pos (l*(u-1));change -Real.exp _/l-(-1)/l≤1/l
 rw[←sub_div,div_le_div_iff_of_pos_right hl];linarith
lemma avadd(l:ℝ)(Y Z:X)(u:ℝ):avg l (Y+Z) u=avg l Y u+avg l Z u:=by
 have ci(W:X):Continuous (fun r:ℝ=>integrand l W u (ComplexMode.ray u r)):=by apply (ivC l u W).comp;unfold ComplexMode.ray;fun_prop
 unfold avg;rw[←intervalIntegral.integral_add ((ci Y).intervalIntegrable ..) ((ci Z).intervalIntegrable ..)]
 apply intervalIntegral.integral_congr;intro r _;unfold integrand DC.lift;simp[mul_add]
lemma avsmul(l:ℝ)(c:ℂ)(Y:X)(u:ℝ):avg l (c • Y) u=c*avg l Y u:=by
 unfold avg;rw[←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro r _;unfold integrand DC.lift;change _*(c*_) = c*(_*_);ring
def JL{a:ℝ}(ha:a<3)(l:ℝ):X→ₗ[ℂ]X where
 toFun Y:=⟨fun u=>avg l Y u/(normF a u:ℂ),((avC l Y).comp continuous_subtype_val).div (by unfold normF;fun_prop) (fun u=>Complex.ofReal_ne_zero.mpr (Hor.RN.Core.gpos ha u.property).ne')⟩
 map_add' Y Z:=by ext u;change avg l (Y+Z) u/_=avg l Y u/_+avg l Z u/_;rw[avadd,add_div]
 map_smul' c Y:=by ext u;change avg l (c • Y) u/_=c*(avg l Y u/_);rw[avsmul];ring
def TL(l:ℝ):X→ₗ[ℂ]X where
 toFun Y:=⟨fun u=>(1-(u:ℂ))*avg l Y u, (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).mul ((avC l Y).comp continuous_subtype_val)⟩
 map_add' Y Z:=by ext u;change _*avg l (Y+Z) u=_*avg l Y u+_*avg l Z u;rw[avadd,mul_add]
 map_smul' c Y:=by ext u;change _*avg l (c • Y) u=c*(_*avg l Y u);rw[avsmul];ring
lemma JB{a l:ℝ}(ha:a<3)(hl:0<l)(Y:X):‖JL ha l Y‖≤(1/ComplexMode.slope a)*‖Y‖:=by
 have hp:=ComplexMode.slope_pos ha
 apply (ContinuousMap.norm_le _ (mul_nonneg (one_div_nonneg.mpr hp.le) (norm_nonneg Y))).mpr
 intro u;change ‖avg l Y u/(normF a u:ℂ)‖≤_
 have k:=lower ha u.property.1 u.property.2
 rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (hp.le.trans k)]
 calc _≤ ‖Y‖/normF a u:=div_le_div_of_nonneg_right (avB hl Y u.property) (hp.le.trans k)
      _≤ ‖Y‖/ComplexMode.slope a:=div_le_div_of_nonneg_left (norm_nonneg _) hp k
      _=_:=by ring
lemma TB{l:ℝ}(hl:0<l)(Y:X):‖TL l Y‖≤(1/l)*‖Y‖:=by
 apply (ContinuousMap.norm_le _ (mul_nonneg (one_div_nonneg.mpr hl.le) (norm_nonneg Y))).mpr
 intro u;change ‖(1-(u:ℂ))*avg l Y u‖≤_;rw[←tailE];exact tailB hl Y u.property
def J{a l:ℝ}(ha:a<3)(hl:0<l):EndR:=(JL ha l).mkContinuous (1/ComplexMode.slope a) (JB ha hl)
def T{l:ℝ}(hl:0<l):EndR:=(TL l).mkContinuous (1/l) (TB hl)
theorem Jnorm{a l:ℝ}(ha:a<3)(hl:0<l):‖J ha hl‖≤1/ComplexMode.slope a:=(JL ha l).mkContinuous_norm_le (one_div_nonneg.mpr (ComplexMode.slope_pos ha).le) _
theorem Tnorm{l:ℝ}(hl:0<l):‖T hl‖≤1/l:=(TL l).mkContinuous_norm_le (one_div_nonneg.mpr hl.le) _
end AdS4CFT3.Planar.Hydro

