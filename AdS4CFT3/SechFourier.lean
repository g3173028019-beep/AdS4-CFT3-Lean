import AdS4CFT3.QuantumGas
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Hyperbolic Fourier identity in the ABJM normalization
The transformation taking the localized Chern–Simons matrix model to the
positive gas uses the Fourier self-reciprocity of `1/(2 cosh(x/2))`.
We derive it from the existing Euler beta integral and gamma reflection
formula, including all factors of 2π, using the sigmoid change of variable.
-/
noncomputable section
namespace AdS4CFT3.Oscillatory
open MeasureTheory Set Filter
open scoped Topology
open AdS4CFT3.QuantumGas

def char (p x : ℝ) : ℂ := Complex.exp (((p*x : ℝ):ℂ)*Complex.I)
def fourierWeight (p : ℝ) : ℝ := boltz ((2*Real.pi)*p)

theorem char_norm (p x : ℝ) : ‖char p x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
private def freq (p : ℝ) : ℂ := 1/2+(p:ℂ)*Complex.I

private theorem beta_pullback (p x : ℝ) :
    let y := Real.sigmoid x
    (y*(1-y)) • (((y:ℂ)^(freq p-1)) * (1-(y:ℂ))^((1-freq p)-1)) =
      (boltz x:ℂ)*char p x := by
  let y := Real.sigmoid x
  let w := 1-y
  have hy : 0 < y := Real.sigmoid_pos _
  have hw : 0 < w := sub_pos.mpr (Real.sigmoid_lt_one x)
  have hrel : y*Real.exp (-x) = w := (Real.sigmoid_mul_rexp_neg x).trans (Real.sigmoid_neg x)
  have hlog : Real.log y = Real.log w+x := by
    have h := congrArg Real.log hrel
    rw [Real.log_mul hy.ne' (Real.exp_pos _).ne',Real.log_exp] at h
    linarith
  have hb : boltz x = w*Real.exp (x/2) := by
    show boltz x = (1-Real.sigmoid x)*Real.exp (x/2)
    rw [←Real.sigmoid_neg,Real.sigmoid_def,neg_neg]
    unfold boltz
    rw [Real.cosh_eq,Real.exp_neg,show Real.exp x=Real.exp (x/2)^2 by
      rw [sq,←Real.exp_add]; congr 1;ring]
    have h := Real.exp_pos (x/2)
    field_simp;ring
  have hj : ((y*w:ℝ):ℂ) = Complex.exp (((Real.log y+Real.log w):ℝ):ℂ) := by
    rw [←Complex.ofReal_exp,Real.exp_add,Real.exp_log hy,Real.exp_log hw]
  have hbC : (boltz x:ℂ) = Complex.exp (((Real.log w+x/2):ℝ):ℂ) := by
    rw [←Complex.ofReal_exp,Real.exp_add,Real.exp_log hw,hb]
  dsimp only
  change (y*w) • ((y:ℂ)^(freq p-1) * (1-(y:ℂ))^((1-freq p)-1)) = _
  rw [show (1-(y:ℂ))=(w:ℂ) by dsimp only [w];push_cast;rfl,
    Complex.real_smul,hj,Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'),←Complex.ofReal_log hy.le,
    ←Complex.ofReal_log hw.le,←mul_assoc,←Complex.exp_add,←Complex.exp_add,hbC,char,←Complex.exp_add]
  congr 1
  rw [hlog]
  unfold freq
  push_cast
  ring

theorem sech_transform (p : ℝ) :
    (∫ x : ℝ, (boltz x:ℂ)*char p x) = ((Real.pi/Real.cosh (Real.pi*p):ℝ):ℂ) := by
  let s := freq p
  let g (y : ℝ) := (y:ℂ)^(s-1) * (1-(y:ℂ))^((1-s)-1)
  have hsubst := integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt)
    (Real.sigmoid_strictMono.monotone.monotoneOn Set.univ) g
  rw [Set.image_univ,Real.range_sigmoid,setIntegral_univ] at hsubst
  have hbeta : (∫ x : ℝ, (boltz x:ℂ)*char p x) = Complex.betaIntegral s (1-s) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    calc _ = ∫ x : ℝ, (Real.sigmoid x*(1-Real.sigmoid x)) • g (Real.sigmoid x) :=
        integral_congr_ae (.of_forall fun x => (beta_pullback p x).symm)
         _ = _ := hsubst.symm
  have hs : 0 < s.re := by norm_num [s,freq,Complex.add_re,Complex.mul_re]
  have ht : 0 < (1-s).re := by norm_num [s,freq,Complex.add_re,Complex.mul_re,Complex.sub_re]
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  rw [show s+(1-s)=1 by ring,Complex.Gamma_one,one_mul,Complex.Gamma_mul_Gamma_one_sub] at hG
  have hsin : Complex.sin ((Real.pi:ℂ)*s) = (Real.cosh (Real.pi*p):ℂ) := by
    rw [show (Real.pi:ℂ)*s = (Real.pi:ℂ)/2+((Real.pi*p:ℝ):ℂ)*Complex.I by
      unfold s freq;push_cast;ring,Complex.sin_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two,
      one_mul,zero_mul,add_zero,Complex.cos_mul_I,Complex.ofReal_cosh]
  rw [hbeta,←hG,hsin];push_cast;rfl

theorem fourierWeight_integrable : Integrable fourierWeight :=
  (integrable_comp_mul_left_iff boltz (R := 2*Real.pi) (by positivity)).2 boltz_integrable

theorem fourierWeight_mass : (∫ p : ℝ, fourierWeight p) = 1/2 := by
  unfold fourierWeight; rw [Measure.integral_comp_mul_left, integral_boltz,
    abs_of_pos (by positivity),smul_eq_mul];field_simp

/-- The precise inverse formula used separately on each hyperbolic matrix entry. -/
theorem sech_inverse (x : ℝ) :
    (∫ p : ℝ, (fourierWeight p:ℂ)*char x p) = (boltz x:ℂ) := by
  let a : ℝ := 2*Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  let g (t : ℝ) : ℂ := (boltz t:ℂ)*char (x/a) t
  have hchar (p : ℝ) : char (x/a) (a*p) = char x p := by
    unfold char; congr 3; field_simp
  have hfun : (fun p => (fourierWeight p:ℂ)*char x p) = (fun p => g (a*p)) := by
    funext p;dsimp only [g];rw [hchar];rfl
  rw [hfun,Measure.integral_comp_mul_left,abs_of_pos (by positivity)]
  unfold g
  rw [sech_transform, Complex.real_smul,←Complex.ofReal_mul]
  congr 1
  have harg : Real.pi*(x/a)=x/2 := by dsimp [a];field_simp
  rw [harg]
  unfold boltz a
  field_simp

#print axioms sech_inverse
end AdS4CFT3.Oscillatory
