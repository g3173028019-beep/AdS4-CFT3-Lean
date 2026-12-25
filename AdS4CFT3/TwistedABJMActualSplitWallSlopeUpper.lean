import AdS4CFT3.TwistedABJMActualSplitInteriorSlopeLower
/-!
# True aggregate log-slope bound by the two angular wall distances

For the exact sinh aggregate the denominator norm is minimized
at zero radial separation; its square also dominates
(cosh t - 1)^2. This yields a radial-distance-independent bound
4/(sin wall - sin angle) on each of the two quotient terms.
There is no uniform angular margin assumption.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

lemma actual_split_cosh_norm_le_cosh(s:ℂ):‖Complex.cosh s‖≤Real.cosh s.re:=by
  have E:‖Complex.cosh s‖^2=Real.cosh s.re^2-Real.sin s.im^2:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,(actual_split_cosh_parts s).1,
      (actual_split_cosh_parts s).2]
    calc
      _=Real.cosh s.re^2*(Real.sin s.im^2+Real.cos s.im^2)-
          (Real.cosh s.re^2-Real.sinh s.re^2)*Real.sin s.im^2:=by ring
      _=_:=by rw [Real.sin_sq_add_cos_sq,Real.cosh_sq_sub_sinh_sq];ring
  nlinarith [norm_nonneg (Complex.cosh s),Real.cosh_pos s.re,sq_nonneg (Real.sin s.im)]

lemma actual_split_wall_den_normSq(a:ℝ)(s:ℂ):
    Complex.normSq (Complex.sinh s-I*(Real.sin a:ℂ))=
      (Real.sin a-Real.sin s.im)^2+
      (Real.cosh s.re-1)*(Real.cosh s.re+1-2*Real.sin a*Real.sin s.im):=by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,one_mul,zero_sub,sub_zero,sub_self,add_zero]
  rw [(actual_split_sinh_parts s).1,(actual_split_sinh_parts s).2]
  calc
    _=Real.sinh s.re^2*(Real.sin s.im^2+Real.cos s.im^2)+
        (Real.cosh s.re^2-Real.sinh s.re^2)*Real.sin s.im^2+
        Real.sin a^2-2*Real.cosh s.re*Real.sin a*Real.sin s.im:=by ring
    _=_:=by rw [Real.sin_sq_add_cos_sq,Real.cosh_sq_sub_sinh_sq];
            nlinarith [Real.cosh_sq_sub_sinh_sq s.re]

lemma actual_split_sin_product_le_one(a b:ℝ):Real.sin a*Real.sin b≤1:=by
  calc
    _≤|Real.sin a*Real.sin b|:=le_abs_self _
    _=|Real.sin a| *|Real.sin b|:=abs_mul _ _
    _≤1*1:=mul_le_mul (Real.abs_sin_le_one a) (Real.abs_sin_le_one b) (abs_nonneg _) (by norm_num)
    _=1:=by norm_num

theorem actual_split_wall_den_norm_lower(a:ℝ)(s:ℂ)
    (G:0<Real.sin a-Real.sin s.im):
    Real.sin a-Real.sin s.im≤‖Complex.sinh s-I*(Real.sin a:ℂ)‖ ∧
      Real.cosh s.re-1≤‖Complex.sinh s-I*(Real.sin a:ℂ)‖:=by
  have E:=actual_split_wall_den_normSq a s
  rw [Complex.normSq_eq_norm_sq] at E
  have C:=Real.one_le_cosh s.re
  have P:=actual_split_sin_product_le_one a s.im
  have Q:0≤(Real.cosh s.re-1)*(Real.cosh s.re+1-2*Real.sin a*Real.sin s.im):=
    mul_nonneg (by linarith) (by linarith)
  have R:(Real.cosh s.re-1)^2≤
      (Real.cosh s.re-1)*(Real.cosh s.re+1-2*Real.sin a*Real.sin s.im):=by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  exact ⟨by nlinarith [norm_nonneg (Complex.sinh s-I*(Real.sin a:ℂ))],
    by nlinarith [norm_nonneg (Complex.sinh s-I*(Real.sin a:ℂ)),sq_nonneg (Real.sin a-Real.sin s.im)]⟩

theorem actual_split_wall_quotient_upper(a:ℝ)(s:ℂ)
    (G:0<Real.sin a-Real.sin s.im):
    ‖Complex.cosh s/(Complex.sinh s-I*(Real.sin a:ℂ))‖≤4/(Real.sin a-Real.sin s.im):=by
  let A:=Real.sin a-Real.sin s.im
  let B:=‖Complex.sinh s-I*(Real.sin a:ℂ)‖
  let C:=Real.cosh s.re
  have D:=actual_split_wall_den_norm_lower a s G
  have A0:0<A:=G
  have A2:A≤2:=by
    dsimp [A]
    linarith [Real.sin_le_one a,Real.neg_one_le_sin s.im]
  have B0:0<B:=A0.trans_le D.1
  have C0:0<C:=Real.cosh_pos _
  rw [norm_div]
  change ‖Complex.cosh s‖/B≤4/A
  by_cases H:C≤2
  · calc
      _≤C/B:=div_le_div_of_nonneg_right (actual_split_cosh_norm_le_cosh s) B0.le
      _≤2/A:=(div_le_div_of_nonneg_right H B0.le).trans (div_le_div_of_nonneg_left (by norm_num) A0 D.1)
      _≤_:=div_le_div_of_nonneg_right (by norm_num) A0.le
  · have L:C/2≤B:=by linarith [D.2]
    have E:C/B≤2:=(div_le_iff₀ B0).mpr (by linarith)
    calc
      _≤C/B:=div_le_div_of_nonneg_right (actual_split_cosh_norm_le_cosh s) B0.le
      _≤2:=E
      _≤_ :=(le_div_iff₀ A0).mpr (by linarith)

theorem actual_split_natural_slope_wall_upper(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):
    ‖actualSplitNaturalSlope a b s‖≤4/(Real.sin a-Real.sin s.im)+4/(Real.sin b+Real.sin s.im):=by
  have TR:=actual_split_natural_trig a b P s S
  have U:0<Real.sin a-Real.sin s.im:=by linarith [TR.2.2]
  have L:0<Real.sin b+Real.sin s.im:=by linarith [TR.2.1]
  have G:=actual_split_wall_quotient_upper a s U
  have J:=actual_split_wall_quotient_upper b (-s) (by simpa only [Complex.neg_im,Real.sin_neg,sub_neg_eq_add] using L)
  rw [Complex.cosh_neg,Complex.sinh_neg,show -Complex.sinh s-I*(Real.sin b:ℂ)=
    -(Complex.sinh s+I*(Real.sin b:ℂ)) by ring,div_neg,norm_neg,
    Complex.neg_im,Real.sin_neg,sub_neg_eq_add] at J
  unfold actualSplitNaturalSlope
  calc
    _≤‖Complex.cosh s/(Complex.sinh s+I*(Real.sin b:ℂ))‖+
      ‖Complex.cosh s/(Complex.sinh s-I*(Real.sin a:ℂ))‖:=norm_sub_le _ _
    _≤_ :=by rw [add_comm];exact add_le_add G J

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
