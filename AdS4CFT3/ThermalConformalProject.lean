import AdS4CFT3.ThermalConformalProfile

/-! True horocycle projection of the finite regulator at Δ=1. The
transverse resolvent is evaluated first, with the norm integral controlled
through all grazing rays as the singular null surface approaches. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

def projectedA (t v σ:ℝ):ℝ:= -(2*Real.exp v)*(Real.cosh v+Real.cosh t*Real.cos σ)
def projectedB (t v σ:ℝ):ℝ:=2*Real.exp v*coneWidth t σ
lemma projectedA_edge (t v:ℝ):projectedA t v Real.pi=coneMass t v:=by rw[projectedA,Real.cos_pi,coneMass_formula];ring
lemma projectedB_edge (t v:ℝ):projectedB t v Real.pi=0:=by simp[projectedB,coneWidth]
lemma projectedB_pos {t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi)(v:ℝ):0<projectedB t v σ:=
  mul_pos (mul_pos (by norm_num) (Real.exp_pos v)) (mul_pos (Real.sinh_pos_iff.mpr ht) (Real.sin_pos_of_pos_of_lt_pi hσ.1 hσ.2))

lemma projected_gap (t v x σ:ℝ):
    x^2-projectedA t v σ=2*Real.exp v*(Real.cosh (chartRadius (v,x))-coneCenter t σ):=by
  have G:=chart_gap v v x;rw[coneMass_formula,sub_self,mul_zero,mul_zero,zero_sub] at G
  unfold projectedA coneCenter;linear_combination -G

lemma projected_window (t v x σ:ℝ):
    cauchyWindow (coneCenter t σ) (coneWidth t σ) (Real.cosh (chartRadius (v,x)))=2*Real.exp v*cauchyWindow (projectedA t v σ) (projectedB t v σ) (x^2):=by
  let L:=2*Real.exp v;have H:0<L:=by unfold L;positivity
  have G:x^2-projectedA t v σ=L*(Real.cosh (chartRadius (v,x))-coneCenter t σ):=projected_gap t v x σ
  have N:(x^2-projectedA t v σ)^2+(projectedB t v σ)^2=L^2*((Real.cosh (chartRadius (v,x))-coneCenter t σ)^2+(coneWidth t σ)^2):=by rw[G,projectedB];change _+(L*coneWidth t σ)^2=_;ring
  unfold cauchyWindow;rw[N];change _=L*(L*coneWidth t σ/(L^2*_));simp only[div_eq_mul_inv,mul_inv,pow_two];field_simp[H.ne'] <;> ring

lemma projected_size_bound (t v σ:ℝ):
    |coneMass t v|≤chordSize (projectedA t v σ) (projectedB t v σ):=by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp;rw[sq_abs,Real.sq_sqrt (by positivity:0≤(projectedA t v σ)^2+(projectedB t v σ)^2)]
  have CT:1≤Real.cosh v*Real.cosh t:=one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  have P:0≤(1+Real.cos σ)*(2*Real.cosh v*Real.cosh t-(1-Real.cos σ)):=mul_nonneg (by linarith [Real.neg_one_le_cos σ]) (by linarith [Real.neg_one_le_cos σ])
  have S:Real.sinh t^2=Real.cosh t^2-1:=by linarith [Real.cosh_sq_sub_sinh_sq t]
  have C:Real.sin σ^2=1-Real.cos σ^2:=by linarith [Real.sin_sq_add_cos_sq σ]
  have J:(Real.cosh t-Real.cosh v)^2≤(Real.cosh v+Real.cosh t*Real.cos σ)^2+(Real.sinh t*Real.sin σ)^2:=by rw[mul_pow,S,C];nlinarith only[P]
  unfold projectedA projectedB coneWidth;rw[coneMass_formula];nlinarith only[mul_nonneg (sq_nonneg (2*Real.exp v)) (sub_nonneg.mpr J)]

def projectedRetarded (xi:ℝ)(ω:ℂ)(σ:ℝ)(p:ℝ×ℝ):ℂ:=if 0<p.1 then
    (2:ℂ)*Complex.exp (I*ω*(p.1:ℂ))*testH xi p.2*Complex.ofReal (nullProfile (projectedA p.1 p.2 σ) (projectedB p.1 p.2 σ)) else 0

lemma projected_formula {σ t:ℝ}(hσ:σ∈Ioo 0 Real.pi)(ht:0<t)(xi v x:ℝ)(ω:ℂ):
    regulatedRetarded 1 xi ω σ ((t,v),x)=causalGeometryPref xi ω t v*Complex.ofReal (2*Real.exp v*cauchyWindow (projectedA t v σ) (projectedB t v σ) (x^2)):=by
  have W:0<coneWidth t σ:=mul_pos (Real.sinh_pos_iff.mpr ht) (Real.sin_pos_of_pos_of_lt_pi hσ.1 hσ.2)
  unfold regulatedRetarded;dsimp only;rw[if_pos ht,conformal_regulator _ _ _ W,projected_window]

lemma profile_pos {a b:ℝ}(hb:0<b):0<nullProfile a b:=by
  have S:=size_gt_abs (a:=a) hb
  have E:0<(chordSize a b+a)/2:=by linarith [neg_le_abs a]
  unfold nullProfile;exact div_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr E)) ((abs_nonneg a).trans_lt S)

lemma conformal_x_integrable {σ:ℝ}(hσ:σ∈Ioo 0 Real.pi)(xi t v:ℝ)(ω:ℂ):
    Integrable (fun x:ℝ=>regulatedRetarded 1 xi ω σ ((t,v),x)):=by
  by_cases ht:0<t
  · simp_rw[projected_formula hσ ht];have B:=projectedB_pos ht hσ v
    have W:Integrable (fun x:ℝ=>cauchyWindow (projectedA t v σ) (projectedB t v σ) (x^2)):=Integrable.of_integral_ne_zero (by rw[cauchyQuartic_norm B];exact (profile_pos B).ne')
    exact (W.const_mul (2*Real.exp v)).ofReal.const_mul _
  · simp only[regulatedRetarded,if_neg ht];exact integrable_zero ..

theorem conformal_projection {σ:ℝ}(hσ:σ∈Ioo 0 Real.pi)(xi t v:ℝ)(ω:ℂ):
    (∫x:ℝ,regulatedRetarded 1 xi ω σ ((t,v),x))=projectedRetarded xi ω σ (t,v):=by
  by_cases ht:0<t
  · simp_rw[projected_formula hσ ht];rw[integral_const_mul,complex_integral_real,integral_const_mul,cauchyQuartic_norm (projectedB_pos ht hσ v)]
    unfold projectedRetarded;dsimp only;rw[if_pos ht];unfold causalGeometryPref;rw[Real.exp_neg];simp only[Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat]
    field_simp[Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero v)] <;> ring
  · simp only[regulatedRetarded,projectedRetarded,if_neg ht,integral_zero]

lemma conformal_norm_projection {σ:ℝ}(hσ:σ∈Ioo 0 Real.pi)(xi t v:ℝ)(ω:ℂ):
    (∫x:ℝ,‖regulatedRetarded 1 xi ω σ ((t,v),x)‖)=‖projectedRetarded xi ω σ (t,v)‖:=by
  rw[←conformal_projection hσ];by_cases T:0<t
  · simp_rw[projected_formula hσ T];let f:=fun x:ℝ=>2*Real.exp v*cauchyWindow (projectedA t v σ) (projectedB t v σ) (x^2)
    have N(x:ℝ):0≤f x:=by unfold f cauchyWindow;exact mul_nonneg (by positivity) (div_nonneg (projectedB_pos T hσ v).le (by positivity))
    change (∫x:ℝ,‖causalGeometryPref xi ω t v*Complex.ofReal (f x)‖)=‖∫x:ℝ,causalGeometryPref xi ω t v*Complex.ofReal (f x)‖
    simp only[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (N _),integral_const_mul,complex_integral_real,abs_of_nonneg (integral_nonneg N)]
  · simp only[regulatedRetarded,if_neg T,norm_zero,integral_zero]

#print axioms conformal_projection
#print axioms projected_size_bound
end
end AdS4CFT3.Scalar.Thermal
