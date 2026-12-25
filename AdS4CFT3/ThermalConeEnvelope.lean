import AdS4CFT3.ThermalCausalMeasure

/-! Sharp transverse majorants for approaching the light cone from complex
time. Both sides of the singular surface are locally integrated, not only
the timelike interior. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

def tailSlice (d M:ℝ):ℝ→ℝ:={x:ℝ|M<x^2}.indicator (fun x=>(x^2-M)^(-d))
def tailBeta (d:ℝ):ℝ:=AdS4CFT3.AdSContactThree.beta (d-1/2) (1-d)
lemma tailBeta_pos {d:ℝ}(h:1/2<d)(H:d<1):0<tailBeta d:=AdS4CFT3.AdSContactThree.beta_pos (sub_pos.mpr h) (sub_pos.mpr H)
private def tailCoord (M u:ℝ):ℝ:=Real.sqrt M*u^(-(1/2):ℝ)
private lemma tailCoord_div (M:ℝ){u:ℝ}(h:0<u):tailCoord M u=Real.sqrt M/Real.sqrt u:=by rw[tailCoord,Real.rpow_neg h.le,←Real.sqrt_eq_rpow,div_eq_mul_inv]
private lemma tailImage {M:ℝ}(H:0<M):tailCoord M '' Ioo 0 1=Ioi (Real.sqrt M):=by
  have R:=Real.sqrt_pos.mpr H;ext y;constructor
  · rintro ⟨u,hu,rfl⟩;rw[tailCoord_div _ hu.1];apply (lt_div_iff₀ (Real.sqrt_pos.mpr hu.1)).mpr;apply mul_lt_of_lt_one_right R;rw[Real.sqrt_lt' (by norm_num:0<(1:ℝ))];simpa using hu.2
  · intro hy;have hp:=R.trans (show Real.sqrt M<y from hy);let q:=Real.sqrt M/y;have q0:0<q:=div_pos R hp;have q1:q<1:=(div_lt_one hp).mpr hy
    refine ⟨q^2,⟨sq_pos_of_pos q0,by nlinarith [mul_pos q0 (sub_pos.mpr q1)]⟩,?_⟩
    rw[tailCoord_div _ (sq_pos_of_pos q0),Real.sqrt_sq q0.le];unfold q;field_simp
private lemma tailInj {M:ℝ}(H:0<M):InjOn (tailCoord M) (Ioo 0 1):=by
  intro x hx y hy E;rw[tailCoord_div _ hx.1,tailCoord_div _ hy.1] at E
  have R:Real.sqrt M≠0:=(Real.sqrt_pos.mpr H).ne'
  have C:= (div_eq_div_iff (Real.sqrt_pos.mpr hx.1).ne' (Real.sqrt_pos.mpr hy.1).ne').mp E
  exact (Real.sqrt_inj hx.1.le hy.1.le).mp (mul_left_cancel₀ R C.symm)
private lemma tailDeriv (M:ℝ){u:ℝ}(hu:u∈Ioo 0 1):
    HasDerivAt (tailCoord M) (Real.sqrt M*(u^(-(1/2:ℝ)-1)*(-(1/2)))) u:=by
  unfold tailCoord;apply ((Real.hasDerivAt_rpow_const (x:=u) (p:=(-(1/2):ℝ)) (Or.inl hu.1.ne')).const_mul (Real.sqrt M)).congr_deriv;ring
private lemma tailJac {d M u:ℝ}(hM:0<M)(hu:u∈Ioo 0 1):
    |Real.sqrt M*(u^(-(1/2:ℝ)-1)*(-(1/2)))| • ((tailCoord M u)^2-M)^(-d)=
    (1/2*M^(1/2-d))*(u^((d-1/2)-1)*(1-u)^((1-d)-1)):=by
  have U:0<1-u:=sub_pos.mpr hu.2
  have E:(tailCoord M u)^2-M=M*(1-u)/u:=by rw[tailCoord_div _ hu.1,div_pow,Real.sq_sqrt hM.le,Real.sq_sqrt hu.1.le];field_simp[hu.1.ne'] <;> ring
  have F: M^(1/2-d)=Real.sqrt M*M^(-d):=by rw[sub_eq_add_neg,Real.rpow_add hM,←Real.sqrt_eq_rpow]
  have G: u^((d-1/2)-1)=u^(-(1/2:ℝ)-1)*u^d:=by rw[←Real.rpow_add hu.1];congr 1;ring
  have N:Real.sqrt M*(u^(-(1/2:ℝ)-1)*(-(1/2)))≤0:=by have P:=Real.rpow_pos_of_pos hu.1 (-(1/2:ℝ)-1);nlinarith [Real.sqrt_nonneg M,mul_nonneg (Real.sqrt_nonneg M) P.le]
  rw[abs_of_nonpos N,smul_eq_mul,E,F,G,show (1-d)-1= -d by ring,Real.div_rpow (mul_nonneg hM.le U.le) hu.1.le,Real.mul_rpow hM.le U.le,Real.rpow_neg hu.1.le];simp only[div_eq_mul_inv,inv_inv];ring

theorem exterior_transverse {d M:ℝ}(hd:1/2<d)(hD:d<1)(hM:0<M):
    (∫x:ℝ,tailSlice d M x)=M^(1/2-d)*tailBeta d:=by
  have E:(fun x:ℝ=>tailSlice d M |x|)=tailSlice d M:=by funext x;simp[tailSlice,Set.indicator,Set.mem_ofPred_eq,sq_abs]
  rw[←E,integral_comp_abs]
  have S:MeasurableSet {x:ℝ|M<x^2}:=measurableSet_lt measurable_const (by fun_prop)
  have A:Ioi (0:ℝ)∩{x:ℝ|M<x^2}=Ioi (Real.sqrt M):=by
    ext x;constructor
    · rintro ⟨hx,h⟩;change M<x^2 at h;exact (Real.sqrt_lt' hx).mpr h
    · intro h;have hp:0<x:=(Real.sqrt_pos.mpr hM).trans h;exact ⟨hp,(Real.sqrt_lt' hp).mp h⟩
  unfold tailSlice;rw[setIntegral_indicator S,A]
  have J:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun u hu=>(tailDeriv M hu).hasDerivWithinAt) (tailInj hM) (fun x=>(x^2-M)^(-d));rw[tailImage hM] at J
  rw[J,setIntegral_congr_fun measurableSet_Ioo (fun u hu=>tailJac hM hu),integral_const_mul]
  have B:=AdS4CFT3.JacobiNorm.beta_integral (sub_pos.mpr hd) (sub_pos.mpr hD)
  rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at B
  rw[B];unfold tailBeta AdS4CFT3.AdSContactThree.beta;ring

def absSlice (d M x:ℝ):ℝ:=|x^2-M|^(-d)
def envelopeC (d:ℝ):ℝ:=coneBeta d+tailBeta d+transverseConst d
lemma envelopeC_pos {d:ℝ}(hd:1/2<d)(hD:d<1):0<envelopeC d:=add_pos (add_pos (coneBeta_pos hD) (tailBeta_pos hd hD)) (AdS4CFT3.AdSContactThree.beta_pos (by norm_num) (sub_pos.mpr hd))
lemma absSlice_split {d:ℝ}(hd:0<d)(M:ℝ):absSlice d M=coneSlice d M+tailSlice d M:=by
  funext x;rcases lt_trichotomy (x^2) M with h|h|h
  · simp [absSlice,coneSlice,tailSlice,Set.indicator,Set.mem_ofPred_eq,h,not_lt.mpr h.le,abs_of_neg (sub_neg.mpr h)]
  · simp [absSlice,coneSlice,tailSlice,Set.indicator,Set.mem_ofPred_eq,h,Real.zero_rpow (neg_ne_zero.mpr hd.ne')]
  · simp [absSlice,coneSlice,tailSlice,Set.indicator,Set.mem_ofPred_eq,h,not_lt.mpr h.le,abs_of_pos (sub_pos.mpr h)]

/-- Uniform absolute transverse majorant for either sign of the cone mass.
The isolated grazing case M=0 is excluded; it is null in the time-height plane. -/
theorem abs_transverse {d M:ℝ}(hd:1/2<d)(hD:d<1)(hm:M≠0):
    Integrable (absSlice d M) ∧ (∫x:ℝ,absSlice d M x)≤envelopeC d*|M|^(-(d-1/2)):=by
  have T:0<transverseConst d:=AdS4CFT3.AdSContactThree.beta_pos (by norm_num) (sub_pos.mpr hd)
  rcases lt_or_gt_of_ne hm with H|H
  · have P:0< -M:=neg_pos.mpr H
    have E:absSlice d M=fun x:ℝ=>(-M+x^2)^(-d):=by funext x;rw[absSlice,abs_of_pos (by linarith [sq_nonneg x]:0<x^2-M)];congr 1;ring
    rw[E];obtain ⟨J,V⟩:=horizontal_integral hd P;rw[V,abs_of_neg H];exact ⟨J,mul_le_mul_of_nonneg_right (by unfold envelopeC;linarith [coneBeta_pos hD,tailBeta_pos hd hD]) (Real.rpow_nonneg P.le _)⟩
  · have I:Integrable (tailSlice d M):=Integrable.of_integral_ne_zero (by rw[exterior_transverse hd hD H];exact (mul_pos (Real.rpow_pos_of_pos H _) (tailBeta_pos hd hD)).ne')
    rw[absSlice_split (by linarith:0<d)];simp only[Pi.add_apply];rw[integral_add (cone_integrable H hD) I,cone_transverse H hD,exterior_transverse hd hD H,abs_of_pos H,show 1/2-d=-(d-1/2) by ring]
    constructor
    · exact (cone_integrable H hD).add I
    · unfold envelopeC;nlinarith [mul_nonneg T.le (Real.rpow_nonneg H.le (-(d-1/2)))]

#print axioms abs_transverse
end
end AdS4CFT3.Scalar.Thermal
