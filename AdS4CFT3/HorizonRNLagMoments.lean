import AdS4CFT3.HorizonRNLinearGreen
import AdS4CFT3.PlanarComplexInterchange
import AdS4CFT3.PlanarComplexOperators
/-! # Absolutely bounded frequency derivatives of the charged Green operator
Expanding about any positive real s=σ, the coefficient kernels are bounded
uniformly in n and throughout the entire semi-infinite tortoise throat.
The extra exp(-2σL) at the center is essential to this uniform bound. -/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Moments
open Kernel
def scale(a σ v r:ℝ):=2*σ*ComplexMode.lag a v r
def m(x:ℝ)(n:ℕ):ℂ:=((Real.exp (-x)*(-x)^n/(n.factorial:ℝ):ℝ):ℂ)
def wt(a:ℝ)(D:X)(v:ℝ):ℂ:=if v∈Ico (0:ℝ) 1 then DC.lift D v/(normF a v:ℂ) else 0
def ker(a σ:ℝ)(D:X)(n:ℕ)(Y:X)(v r:ℝ):=wt a D v*m (scale a σ v r) n*DC.lift Y (ComplexMode.ray v r)
def inn(a σ:ℝ)(D:X)(n:ℕ)(Y:X)(v:ℝ):=∫r in (0:ℝ)..1,ker a σ D n Y v r
def out(a σ:ℝ)(D:X)(n:ℕ)(Y:X)(u:ℝ):=∫v in u..1,inn a σ D n Y v
lemma scaleP{a σ:ℝ}(ha:a<3)(hs:0<σ)(v r:ℝ):0≤scale a σ v r:=by
 unfold scale;apply mul_nonneg (by positivity)
 by_cases h:r∈Ioc (0:ℝ) 1
 · exact (ComplexMode.lag_estimate ha h v).1
 · simp[ComplexMode.lag,h]
lemma mB{x:ℝ}(hx:0≤x)(n:ℕ):‖m x n‖≤1:=by
 have h:=Real.pow_div_factorial_le_exp x hx n
 rw[m,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_of_nonneg hx,abs_of_pos (Real.exp_pos _),abs_of_pos (Nat.cast_pos.mpr n.factorial_pos),Real.exp_neg]
 calc _=(x^n/(n.factorial:ℝ))/Real.exp x:=by ring
      _≤1:=(div_le_one (Real.exp_pos _)).mpr h
lemma wtM(a:ℝ)(D:X):Measurable (wt a D):=by
 unfold wt;apply Measurable.ite measurableSet_Ico _ measurable_const
 apply (DC.liftC D).measurable.div;apply Complex.continuous_ofReal.measurable.comp;unfold normF;fun_prop
lemma wtB{a:ℝ}(ha:a<3)(D:X)(v:ℝ):‖wt a D v‖≤cost a D:=by
 unfold wt;split_ifs with h
 · have hp:=ComplexMode.slope_pos ha;have hq:=lower ha h.1 h.2.le
   rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (hp.le.trans hq)]
   exact (div_le_div_of_nonneg_right (DC.lift_bound D v) (hp.le.trans hq)).trans (div_le_div_of_nonneg_left (norm_nonneg _) hp hq)
 · simpa using cost_non ha D
lemma kerM{a:ℝ}(ha:a<3)(σ:ℝ)(D:X)(n:ℕ)(Y:X):Measurable (fun p:ℝ×ℝ=>ker a σ D n Y p.1 p.2):=by
 have t:Measurable (fun p:ℝ×ℝ=>scale a σ p.1 p.2):=(ComplexMode.lag_m ha).const_mul (2*σ)
 have cm:Continuous (fun x=>m x n):=by unfold m;fun_prop
 have cr:Continuous (fun p:ℝ×ℝ=>ComplexMode.ray p.1 p.2):=by unfold ComplexMode.ray;fun_prop
 exact (((wtM a D).comp measurable_fst).mul (cm.measurable.comp t) |>.mul ((DC.liftC Y).measurable.comp cr.measurable))
lemma kerB{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X)(n:ℕ)(Y:X)(v r:ℝ):‖ker a σ D n Y v r‖≤cost a D*‖Y‖:=by
 unfold ker;rw[norm_mul,norm_mul]
 exact mul_le_mul ((mul_le_mul (wtB ha D v) (mB (scaleP ha hs v r) n) (norm_nonneg _) (cost_non ha D)).trans_eq (mul_one _)) (DC.lift_bound Y _) (norm_nonneg _) (cost_non ha D)
lemma kerI{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X)(n:ℕ)(Y:X)(v:ℝ):IntervalIntegrable (ker a σ D n Y v) volume 0 1:=
 DC.bounded_int ((kerM ha σ D n Y).comp ((measurable_const (a:=v)).prodMk measurable_id)) (kerB ha hs D n Y v) 0 1
lemma innM{a:ℝ}(ha:a<3)(σ:ℝ)(D:X)(n:ℕ)(Y:X):Measurable (inn a σ D n Y):=by
 unfold inn;simp_rw[intervalIntegral.integral_of_le zero_le_one];exact (kerM ha σ D n Y).stronglyMeasurable.integral_prod_right'.measurable
lemma innB{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X)(n:ℕ)(Y:X)(v:ℝ):‖inn a σ D n Y v‖≤cost a D*‖Y‖:=by
 simpa [inn] using intervalIntegral.norm_integral_le_of_norm_le_const (f:=ker a σ D n Y v) (a:=(0:ℝ)) (b:=1) (fun r _=>kerB ha hs D n Y v r)
lemma innI{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X)(n:ℕ)(Y:X)(u v:ℝ):IntervalIntegrable (inn a σ D n Y) volume u v:=
 DC.bounded_int (innM ha σ D n Y) (innB ha hs D n Y) u v
lemma outB{a σ u:ℝ}(ha:a<3)(hs:0<σ)(D:X)(n:ℕ)(Y:X)(h:u∈Icc (0:ℝ) 1):‖out a σ D n Y u‖≤cost a D*‖Y‖:=by
 have b:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=inn a σ D n Y) (a:=u) (b:=1) (fun v _=>innB ha hs D n Y v)
 rw[abs_of_nonneg (sub_nonneg.mpr h.2)] at b;exact b.trans (mul_le_of_le_one_right (mul_nonneg (cost_non ha D) (norm_nonneg Y)) (by linarith [h.1]))
lemma inn_add{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X)(n:ℕ)(W Y:X)(v:ℝ):inn a σ D n (W+Y) v=inn a σ D n W v+inn a σ D n Y v:=by
 unfold inn;rw[←intervalIntegral.integral_add (kerI ha hs D n W v) (kerI ha hs D n Y v)]
 apply intervalIntegral.integral_congr;intro r _;unfold ker DC.lift;simp[mul_add]
lemma inn_smul(a σ:ℝ)(D:X)(n:ℕ)(c:ℂ)(Y:X)(v:ℝ):inn a σ D n (c • Y) v=c*inn a σ D n Y v:=by
 unfold inn;rw[←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr
 intro r _;unfold ker DC.lift;change _*(c*_) = c*(_*_);ring
def bdyL{a σ:ℝ}(ha:a<3)(hs:0<σ)(n:ℕ):X→ₗ[ℂ]ℂ where
 toFun Y:=inn a σ 1 n Y 0
 map_add' W Y:=inn_add ha hs 1 n W Y 0
 map_smul' c Y:=inn_smul a σ 1 n c Y 0
def radL{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X)(n:ℕ):X→ₗ[ℂ]X where
 toFun Y:=⟨fun u=>out a σ D n Y u,(DC.tailC (innI ha hs D n Y) 1).comp continuous_subtype_val⟩
 map_add' W Y:=by
  ext u;change out a σ D n (W+Y) u=out a σ D n W u+out a σ D n Y u;unfold out;simp_rw[inn_add ha hs];exact intervalIntegral.integral_add (innI ha hs D n W ..) (innI ha hs D n Y ..)
 map_smul' c Y:=by
  ext u;change out a σ D n (c • Y) u=c*out a σ D n Y u;unfold out;simp_rw[inn_smul];exact intervalIntegral.integral_const_mul ..
lemma radBound{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X)(n:ℕ)(Y:X):‖radL ha hs D n Y‖≤cost a D*‖Y‖:=
 (ContinuousMap.norm_le _ (mul_nonneg (cost_non ha D) (norm_nonneg Y))).mpr (fun u=>outB ha hs D n Y u.property)
def Om{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X)(n:ℕ):X→L[ℂ]X:=(radL ha hs D n).mkContinuous (cost a D) (radBound ha hs D n)
def Jm{a σ:ℝ}(ha:a<3)(hs:0<σ)(n:ℕ):X→L[ℂ]ℂ:=(bdyL ha hs n).mkContinuous (cost a 1) (fun Y=>innB ha hs 1 n Y 0)
lemma OmB{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X)(n:ℕ):‖Om ha hs D n‖≤cost a D:=(radL ha hs D n).mkContinuous_norm_le (cost_non ha D) _
lemma JmB{a σ:ℝ}(ha:a<3)(hs:0<σ)(n:ℕ):‖Jm ha hs n‖≤cost a 1:=(bdyL ha hs n).mkContinuous_norm_le (cost_non ha 1) _
end AdS4CFT3.Planar.Hor.RN.Moments

