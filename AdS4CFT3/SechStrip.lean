import AdS4CFT3.SechFourier
import AdS4CFT3.TiltedGas
/-! # Sech transform throughout its convergence strip
Euler beta and reflection establish the complex shifted matter determinant
entry used by the original two-source Abel integral. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Set Filter
open scoped Topology
def cx (p:ℂ) (x:ℝ):ℂ:=Complex.exp (p*x*Complex.I)
private def freqC (p:ℂ):ℂ:=1/2+p*Complex.I
private theorem beta_pullbackC (p:ℂ) (x:ℝ) :
    let y := Real.sigmoid x
    (y*(1-y)) • (((y:ℂ)^(freqC p-1)) * (1-(y:ℂ))^((1-freqC p)-1)) =
      (boltz x:ℂ)*cx p x := by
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
  change (y*w) • ((y:ℂ)^(freqC p-1) * (1-(y:ℂ))^((1-freqC p)-1)) = _
  rw [show (1-(y:ℂ))=(w:ℂ) by dsimp only [w];push_cast;rfl,
    Complex.real_smul,hj,Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'),←Complex.ofReal_log hy.le,
    ←Complex.ofReal_log hw.le,←mul_assoc,←Complex.exp_add,←Complex.exp_add,hbC,cx,←Complex.exp_add]
  congr 1
  rw [hlog]
  unfold freqC
  push_cast
  ring


theorem sech_transformC {p:ℂ} (hp:|p.im|<1/2) :
    (∫ x:ℝ,(boltz x:ℂ)*cx p x)=(Real.pi:ℂ)/Complex.cosh ((Real.pi:ℂ)*p) := by
  let s := freqC p
  let g (y : ℝ) := (y:ℂ)^(s-1) * (1-(y:ℂ))^((1-s)-1)
  have hsubst := integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt)
    (Real.sigmoid_strictMono.monotone.monotoneOn Set.univ) g
  rw [Set.image_univ,Real.range_sigmoid,setIntegral_univ] at hsubst
  have hbeta : (∫ x : ℝ, (boltz x:ℂ)*cx p x) = Complex.betaIntegral s (1-s) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    calc _ = ∫ x : ℝ, (Real.sigmoid x*(1-Real.sigmoid x)) • g (Real.sigmoid x) :=
        integral_congr_ae (.of_forall fun x => (beta_pullbackC p x).symm)
         _ = _ := hsubst.symm
  have hs : 0 < s.re := by simp [s,freqC,Complex.add_re,Complex.mul_re];linarith [(abs_lt.mp hp).2]
  have ht : 0 < (1-s).re := by simp [s,freqC,Complex.add_re,Complex.mul_re,Complex.sub_re];linarith [(abs_lt.mp hp).1]
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  rw [show s+(1-s)=1 by ring,Complex.Gamma_one,one_mul,Complex.Gamma_mul_Gamma_one_sub] at hG

  have hsin:Complex.sin ((Real.pi:ℂ)*s)=Complex.cosh ((Real.pi:ℂ)*p) := by
    rw [show (Real.pi:ℂ)*s=(Real.pi:ℂ)/2+((Real.pi:ℂ)*p)*Complex.I by unfold s freqC;ring,
      Complex.sin_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two,one_mul,zero_mul,add_zero,Complex.cos_mul_I]
  rw [hbeta,←hG,hsin]
def boltzC (x:ℂ):ℂ:=(2*Complex.cosh (x/2))⁻¹
lemma inverse_strip {x:ℂ} (hx:|x.im|<Real.pi):
    (∫p:ℝ,(fourierWeight p:ℂ)*cx x p)=boltzC x := by
  let a:ℝ:=2*Real.pi
  have ha:0<a:=by dsimp [a];positivity
  have hc:(a:ℂ)≠0:=by exact_mod_cast ha.ne'
  let g(t:ℝ):=(boltz t:ℂ)*cx (x/a) t
  have he(p:ℝ):cx (x/a) (a*p)=cx x p:=by
    unfold cx;congr 1;push_cast;field_simp
  have hf:(fun p:ℝ=>(fourierWeight p:ℂ)*cx x p)=(fun p=>g (a*p)):=by funext p;unfold g;rw [he];rfl
  have hp:|(x/(a:ℂ)).im|<1/2:=by
    rw [Complex.div_ofReal_im,abs_div,abs_of_pos ha]
    apply (div_lt_iff₀ ha).mpr;dsimp [a];linarith
  have hg:(Real.pi:ℂ)*(x/a)=x/2:=by unfold a;push_cast;field_simp
  rw [hf,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ha),Complex.real_smul]
  unfold g;rw [sech_transformC hp,hg,boltzC];push_cast;unfold a;push_cast
  by_cases h:Complex.cosh (x/2)=0
  · simp [h]
  · have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_pos.ne'
    field_simp
end AdS4CFT3.MassGas.Mixed
