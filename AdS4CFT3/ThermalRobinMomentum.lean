import AdS4CFT3.ThermalRobinMode

/-! Exact dependence on transverse hyperbolic momentum. Increasing
imaginary part at fixed positive real part strictly increases the modulus
of the gamma quotient. The strict inequality survives the Euler-product
limit by separating a single interlacing factor, not by assuming a
strict inequality of limits. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def vertical (x y:ℝ):ℂ:=(x:ℂ)+I*(y:ℂ)
lemma vertical_re (x y:ℝ):(vertical x y).re=x:=by simp [vertical,Complex.mul_re]
lemma vertical_im (x y:ℝ):(vertical x y).im=y:=by simp [vertical,Complex.mul_im]
lemma vertical_add (x y a:ℝ):vertical x y+(a:ℂ)=vertical (x+a) y:=by unfold vertical;push_cast;ring
lemma vertical_one (x y:ℝ):vertical x y+1=vertical (x+1) y:=by simpa using vertical_add x y 1
lemma vertical_sq (x y:ℝ):‖vertical x y‖^2=x^2+y^2:=by rw[←Complex.normSq_eq_norm_sq,Complex.normSq_apply,vertical_re,vertical_im];ring
def vertFactor (s x y:ℝ):ℝ:=‖vertical x y/vertical (x+s) y‖
lemma vertFactor_sq (s x y:ℝ):(vertFactor s x y)^2=(x^2+y^2)/((x+s)^2+y^2):=by rw[vertFactor,norm_div,div_pow,vertical_sq,vertical_sq]
lemma vertFactor_pos {s x:ℝ}(S:0<s)(X:0<x)(y:ℝ):0<vertFactor s x y:=norm_pos_iff.mpr (div_ne_zero (re_pos_ne (by rwa[vertical_re])) (re_pos_ne (by rw[vertical_re];positivity)))
lemma vertFactor_strict {s x y t:ℝ}(S:0<s)(X:0<x)(Y:0≤y)(V:y<t):vertFactor s x y<vertFactor s x t:=by
  apply (sq_lt_sq₀ (vertFactor_pos S X y).le (vertFactor_pos S X t).le).mp
  rw[vertFactor_sq,vertFactor_sq];apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have P:0<t^2-y^2:=sub_pos.mpr ((sq_lt_sq₀ Y (Y.trans V.le)).mpr V)
  have Q:0<(x+s)^2-x^2:=sub_pos.mpr ((sq_lt_sq₀ X.le (add_pos X S).le).mpr (lt_add_of_pos_right _ S))
  nlinarith only [mul_pos P Q]
lemma vertProd_mono {s y t:ℝ}(S:0<s)(Y:0≤y)(V:y≤t)(n:ℕ){x:ℝ}(X:0<x):
    ‖interlaceProd s (vertical x y) n‖≤‖interlaceProd s (vertical x t) n‖:=by
  induction n generalizing x with
  | zero=>simp [interlaceProd]
  | succ n IH=>
    rw[interlace_next,interlace_next,norm_mul,norm_mul,vertical_add,vertical_add,vertical_one,vertical_one]
    apply mul_le_mul _ (IH (add_pos X zero_lt_one)) (norm_nonneg _) (norm_nonneg _)
    by_cases A:y=t
    · rw[A]
    · exact (vertFactor_strict S X Y (lt_of_le_of_ne V A)).le
lemma vertical_ratio_mono {s x y t:ℝ}(S:0<s)(X:0<x)(Y:0≤y)(V:y≤t):
    ‖ratioC s (vertical x y)‖≤‖ratioC s (vertical x t)‖:=by
  have T(u:ℝ):Tendsto (fun n:ℕ=>‖Complex.GammaSeq (vertical x u+(s:ℂ)) n/Complex.GammaSeq (vertical x u) n‖) atTop (𝓝 ‖ratioC s (vertical x u)‖):=
    ((Complex.GammaSeq_tendsto_Gamma _).div (Complex.GammaSeq_tendsto_Gamma _) (Complex.Gamma_ne_zero_of_re_pos (by rwa[vertical_re]))).norm
  apply le_of_tendsto_of_tendsto (T y) (T t)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
  rw[gammaSeq_ratio s (by rwa[vertical_re]) N,gammaSeq_ratio s (by rwa[vertical_re]) N,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (vertProd_mono S Y V _ X) (norm_nonneg _)

lemma ratioC_next {s:ℝ}{z:ℂ}(S:0<s)(X:0<z.re):ratioC s z=z/(z+(s:ℂ))*ratioC s (z+1):=by
  have A:0<(z+(s:ℂ)).re:=by simp only[Complex.add_re,Complex.ofReal_re];positivity
  unfold ratioC;rw[show z+1+(s:ℂ)=z+(s:ℂ)+1 by ring,Complex.Gamma_add_one _ (re_pos_ne A),Complex.Gamma_add_one _ (re_pos_ne X)]
  field_simp[re_pos_ne A,re_pos_ne X,Complex.Gamma_ne_zero_of_re_pos X]
lemma vertical_ratio_step {s x:ℝ}(S:0<s)(X:0<x)(y:ℝ):
    ‖ratioC s (vertical x y)‖=vertFactor s x y*‖ratioC s (vertical (x+1) y)‖:=by
  rw[ratioC_next S (by rwa[vertical_re]),norm_mul,vertical_add,vertical_one,vertFactor]
theorem vertical_ratio_strict {s x y t:ℝ}(S:0<s)(X:0<x)(Y:0≤y)(V:y<t):
    ‖ratioC s (vertical x y)‖<‖ratioC s (vertical x t)‖:=by
  rw[vertical_ratio_step S X y,vertical_ratio_step S X t]
  have P:0<‖ratioC s (vertical (x+1) y)‖:=lt_of_lt_of_le (ratioR_pos S (add_pos X zero_lt_one)) (by simpa only[vertical_re] using ratioC_mod (z:=vertical (x+1) y) (by rw[vertical_re];positivity) S)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (vertFactor_strict S X Y V) P)
    (mul_le_mul_of_nonneg_left (vertical_ratio_mono S (add_pos X zero_lt_one) Y V.le) (vertFactor_pos S X t).le)

#print axioms vertical_ratio_strict
end
end AdS4CFT3.Scalar.Thermal
