import AdS4CFT3.ThermalCausalLines

/-! Transverse integral on the interior of the light cone, including the
integrable singularity at its moving boundary. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

def coneSlice (d M:ℝ):ℝ→ℝ:={x:ℝ|x^2<M}.indicator (fun x=>(M-x^2)^(-d))
def coneBeta (d:ℝ):ℝ:=AdS4CFT3.AdSContactThree.beta (1/2) (1-d)
lemma coneBeta_pos {d:ℝ}(h:d<1):0<coneBeta d:=AdS4CFT3.AdSContactThree.beta_pos (by norm_num) (sub_pos.mpr h)
lemma coneSlice_eq_zero {M x:ℝ}(h:M≤x^2)(d:ℝ):coneSlice d M x=0:=by exact indicator_of_notMem (not_lt.mpr h) _
lemma coneSlice_eq {M x:ℝ}(h:x^2<M)(d:ℝ):coneSlice d M x=(M-x^2)^(-d):=by exact indicator_of_mem h _
lemma coneSlice_nonneg (d M x:ℝ):0≤coneSlice d M x:=by by_cases h:x^2<M;rw[coneSlice_eq h];exact Real.rpow_nonneg (sub_nonneg.mpr h.le) _;rw[coneSlice_eq_zero (le_of_not_gt h)]
private def coneCoord (M x:ℝ):ℝ:=Real.sqrt M*Real.sqrt x
private lemma coneImage {M:ℝ}(hM:0<M):coneCoord M '' Ioo 0 1=Ioo 0 (Real.sqrt M):=by
  have R:=Real.sqrt_pos.mpr hM;ext y;constructor
  · rintro ⟨u,hu,rfl⟩;refine ⟨mul_pos R (Real.sqrt_pos.mpr hu.1),?_⟩;exact mul_lt_of_lt_one_right R (by rw[Real.sqrt_lt' (by norm_num:0<(1:ℝ))];simpa using hu.2)
  · intro hy;let q:=y/Real.sqrt M;have p:0<q:=div_pos hy.1 R;have o:q<1:=(div_lt_one R).mpr hy.2
    refine ⟨q^2,⟨sq_pos_of_pos p,by nlinarith [mul_pos p (sub_pos.mpr o)]⟩,?_⟩
    unfold coneCoord;rw[Real.sqrt_sq p.le];unfold q;field_simp
private lemma coneInj {M:ℝ}(hM:0<M):InjOn (coneCoord M) (Ioo 0 1):=by
  intro x hx y hy E;unfold coneCoord at E;have H:=mul_left_cancel₀ (Real.sqrt_pos.mpr hM).ne' E;exact (Real.sqrt_inj hx.1.le hy.1.le).mp H
private lemma coneDeriv (M:ℝ){u:ℝ}(hu:u∈Ioo 0 1):HasDerivAt (coneCoord M) (Real.sqrt M*(1/(2*Real.sqrt u))) u:=
  (Real.hasDerivAt_sqrt hu.1.ne').const_mul (Real.sqrt M)
private lemma coneJac {M u:ℝ}(hM:0<M)(hu:u∈Ioo 0 1)(d:ℝ):
    |Real.sqrt M*(1/(2*Real.sqrt u))| • (M-(coneCoord M u)^2)^(-d)=
    (1/2*M^(1/2-d))*(u^((1/2:ℝ)-1)*(1-u)^((1-d)-1)):=by
  have R:0<Real.sqrt M:=Real.sqrt_pos.mpr hM;have S:0<Real.sqrt u:=Real.sqrt_pos.mpr hu.1
  have E:M-(coneCoord M u)^2=M*(1-u):=by unfold coneCoord;rw[mul_pow,Real.sq_sqrt hM.le,Real.sq_sqrt hu.1.le];ring
  have H:(Real.sqrt u)⁻¹=u^(-(1/2):ℝ):=by rw[Real.sqrt_eq_rpow,Real.rpow_neg hu.1.le]
  rw[abs_of_pos (mul_pos R (by positivity)),smul_eq_mul,E,Real.mul_rpow hM.le (sub_nonneg.mpr hu.2.le),show (1-d)-1= -d by ring,show (1/2:ℝ)-1=-(1/2) by norm_num,Real.rpow_sub hM,←Real.sqrt_eq_rpow,←H,Real.rpow_neg hM.le];field_simp <;> ring

/-- ∫ (M−x²)^(−Δ) on its actual support, not an analytic continuation. -/
theorem cone_transverse {M d:ℝ}(hM:0<M)(hd:d<1):
    (∫x:ℝ,coneSlice d M x)=M^(1/2-d)*coneBeta d:=by
  have E:(fun x:ℝ=>coneSlice d M |x|)=coneSlice d M:=by funext x;simp[coneSlice,Set.indicator,Set.mem_setOf_eq,sq_abs]
  rw[←E,integral_comp_abs]
  have S:MeasurableSet {x:ℝ|x^2<M}:=measurableSet_lt (by fun_prop) measurable_const
  have D:Ioi (0:ℝ)∩{x:ℝ|x^2<M}=Ioo 0 (Real.sqrt M):=by
    ext x;constructor
    · rintro ⟨hx,h⟩;change x^2<M at h;exact ⟨hx,(Real.lt_sqrt (by exact le_of_lt hx)).mpr h⟩
    · rintro ⟨hx,h⟩;exact ⟨hx,(Real.lt_sqrt hx.le).mp h⟩
  unfold coneSlice;rw[setIntegral_indicator S,D]
  have J:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun u hu=>(coneDeriv M hu).hasDerivWithinAt) (coneInj hM) (fun x=>(M-x^2)^(-d));rw[coneImage hM] at J
  rw[J,setIntegral_congr_fun measurableSet_Ioo (fun u hu=>coneJac hM hu d),integral_const_mul]
  have B:=AdS4CFT3.JacobiNorm.beta_integral (by norm_num:0<(1/2:ℝ)) (sub_pos.mpr hd)
  rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at B
  rw[B];unfold coneBeta AdS4CFT3.AdSContactThree.beta;ring

lemma cone_integrable {M d:ℝ}(hM:0<M)(hd:d<1):Integrable (coneSlice d M):=
  Integrable.of_integral_ne_zero (by rw[cone_transverse hM hd];exact (mul_pos (Real.rpow_pos_of_pos hM _) (coneBeta_pos hd)).ne')

#print axioms cone_transverse
end
end AdS4CFT3.Scalar.Thermal
