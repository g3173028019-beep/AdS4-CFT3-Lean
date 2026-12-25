import AdS4CFT3.ThermalBFUnivalence
import AdS4CFT3.ThermalSpectralShape

/-! On the logarithmic BF branch the *entire* real-frequency loss has a
closed elementary shape. Independent digamma and beta evaluations match
the unit-source horizon transmission, including the numerical factor four. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def bfHalfLine (y:ℝ):ℂ:=vertical (1/2) y
lemma bfHalf_conj (y:ℝ):1-bfHalfLine y=conj (bfHalfLine y):=by
  apply Complex.ext <;> simp only[bfHalfLine,Complex.sub_re,Complex.sub_im,Complex.one_im,Complex.one_re,vertical_re,vertical_im,Complex.conj_re,Complex.conj_im] <;> ring
lemma bfHalf_angle (y:ℝ):(Real.pi:ℂ)*bfHalfLine y=((Real.pi*y:ℝ):ℂ)*I+(Real.pi:ℂ)/2:=by unfold bfHalfLine vertical;push_cast;ring
lemma bfHalf_sin (y:ℝ):Complex.sin ((Real.pi:ℂ)*bfHalfLine y)=(Real.cosh (Real.pi*y):ℂ):=by
  rw[bfHalf_angle,Complex.sin_add_pi_div_two,Complex.cos_mul_I,Complex.ofReal_cosh]
lemma bfHalf_cot (y:ℝ):Complex.cot ((Real.pi:ℂ)*bfHalfLine y)= -((Real.tanh (Real.pi*y):ℂ)*I):=by
  rw[Complex.cot_eq_cos_div_sin,bfHalf_sin,bfHalf_angle,Complex.cos_add_pi_div_two,Complex.sin_mul_I,Real.tanh_eq_sinh_div_cosh,Complex.ofReal_div,←Complex.ofReal_sinh];ring
lemma bfHalf_digamma (y:ℝ):(Complex.digamma (bfHalfLine y)).im=Real.pi/2*Real.tanh (Real.pi*y):=by
  have A:∀n:ℤ,bfHalfLine y≠(n:ℂ):=by
    intro n N;have E:=congrArg Complex.re N;simp only[bfHalfLine,vertical_re,Complex.intCast_re] at E
    have X:(0:ℝ)<n:=by linarith
    have Y:(n:ℝ)<1:=by linarith
    have X':0<n:=by exact_mod_cast X
    have Y':n<1:=by exact_mod_cast Y
    omega
  have V:=Complex.digamma_one_sub A
  rw[bfHalf_conj,dg_conj,bfHalf_cot] at V
  have H:=congrArg Complex.im V
  simp only[Complex.add_im,Complex.conj_im,Complex.mul_im,Complex.mul_re,Complex.neg_im,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,one_mul,mul_one,zero_mul,mul_zero,sub_zero,add_zero,zero_add] at H
  linarith only[H]
lemma bfHalf_gamma (y:ℝ):Complex.normSq (Complex.Gamma (bfHalfLine y))=Real.pi/Real.cosh (Real.pi*y):=by
  apply Complex.ofReal_injective
  rw[Complex.normSq_eq_conj_mul_self,←Complex.Gamma_conj,←bfHalf_conj,mul_comm,Complex.Gamma_mul_Gamma_one_sub,bfHalf_sin,Complex.ofReal_div]
lemma bfHalf_coords (k w:ℝ):aMode 0 k (w:ℂ)=bfHalfLine ((k-w)/2) ∧ bMode 0 k (w:ℂ)=bfHalfLine (-(k+w)/2):=by
  unfold aMode bMode gaussA gaussB horizonExp betaMinus bfHalfLine vertical;push_cast;constructor <;> ring
lemma bf_tanh_loss (k w μ:ℝ):(bfScheme k (w:ℂ) μ).im=
    Real.pi/4*(Real.tanh (Real.pi*((k+w)/2))-Real.tanh (Real.pi*((k-w)/2))):=by
  rw[bfScheme,bfResponse,bfDatum,(bfHalf_coords k w).1,(bfHalf_coords k w).2,Complex.digamma_one]
  simp only[Complex.add_im,Complex.sub_im,Complex.div_im,Complex.neg_im,Complex.ofReal_im,add_zero,neg_zero,Complex.add_re]
  norm_num only[show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,Complex.normSq_ofNat,zero_div,mul_zero,sub_zero,zero_sub,pow_two]
  rw[bfHalf_digamma,bfHalf_digamma,show Real.pi*(-(k+w)/2)= -(Real.pi*((k+w)/2)) by ring,Real.tanh_neg];ring
lemma bf_cosh_pair (x y:ℝ):Real.cosh (x+y)+Real.cosh (x-y)=2*(Real.cosh x*Real.cosh y):=by rw[Real.cosh_add,Real.cosh_sub];ring
lemma bf_tanh_sub (x y:ℝ):Real.pi/4*(Real.tanh x-Real.tanh y)=
    Real.pi/2*Real.sinh (x-y)/(Real.cosh (x+y)+Real.cosh (x-y)):=by
  rw[bf_cosh_pair,Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh,Real.sinh_sub]
  field_simp [(Real.cosh_pos _).ne'] <;> ring
def bfOptical (k w:ℝ):ℝ:=Real.pi/2*Real.sinh (Real.pi*w)/(Real.cosh (Real.pi*k)+Real.cosh (Real.pi*w))
theorem bf_real_spectral_shape (k w μ:ℝ):(bfScheme k (w:ℂ) μ).im=bfOptical k w:=by
  rw[bf_tanh_loss,bf_tanh_sub,bfOptical,show Real.pi*((k+w)/2)-Real.pi*((k-w)/2)=Real.pi*w by ring,show Real.pi*((k+w)/2)+Real.pi*((k-w)/2)=Real.pi*k by ring]
lemma bfOptical_pos (k:ℝ){w:ℝ}(W:0<w):0<bfOptical k w:=by
  unfold bfOptical;exact div_pos (mul_pos (by positivity [Real.pi_pos]) (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos W))) (by positivity)

/-- Direct match between the real-axis loss derived by digamma reflection
and the bulk ingoing radial amplitude derived independently as a beta integral. -/
theorem bf_unit_source_optical (k w μ:ℝ):
    4*(bfScheme k (w:ℂ) μ).im=w*Complex.normSq (Complex.betaIntegral (aMode 0 k (w:ℂ)) (bMode 0 k (w:ℂ))):=by
  let x:=Real.pi*((k+w)/2);let y:=Real.pi*((k-w)/2)
  have X:x+y=Real.pi*k:=by unfold x y;ring
  have Y:x-y=Real.pi*w:=by unfold x y;ring
  let d:=Complex.normSq (Complex.Gamma (1-I*(w:ℂ)))
  have D:d≠0:=(Complex.normSq_pos.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp[Complex.mul_re]))).ne'
  have A:0<(aMode 0 k (w:ℂ)).re:=by rw[(bfHalf_coords k w).1];norm_num [bfHalfLine,vertical_re]
  have B:0<(bMode 0 k (w:ℂ)).re:=by rw[(bfHalf_coords k w).2];norm_num [bfHalfLine,vertical_re]
  have Q:aMode 0 k (w:ℂ)+bMode 0 k (w:ℂ)=1-I*(w:ℂ):=by rw[(bfHalf_coords k w).1,(bfHalf_coords k w).2];unfold bfHalfLine vertical;push_cast;ring
  have N:Complex.normSq (Complex.betaIntegral (aMode 0 k (w:ℂ)) (bMode 0 k (w:ℂ)))=(Real.pi/Real.cosh y)*(Real.pi/Real.cosh x)/d:=by
    rw[Complex.betaIntegral_eq_Gamma_mul_div _ _ A B,Q,Complex.normSq_div,Complex.normSq_mul,(bfHalf_coords k w).1,(bfHalf_coords k w).2,bfHalf_gamma,bfHalf_gamma,show Real.pi*(-(k+w)/2)= -x by unfold x;ring,Real.cosh_neg]
  have H:Real.sinh (Real.pi*w)*d=Real.pi*w:=gamma_thermal_width w
  have E:w=Real.sinh (Real.pi*w)*d/Real.pi:=by rw[H];field_simp [Real.pi_ne_zero]
  rw[bf_real_spectral_shape,bfOptical,N,←X,←Y,bf_cosh_pair,Y]
  conv_rhs=>rw[E]
  field_simp [D,(Real.cosh_pos x).ne',(Real.cosh_pos y).ne',Real.pi_ne_zero] <;> ring
#print axioms bf_unit_source_optical
end
end AdS4CFT3.Scalar.Thermal
