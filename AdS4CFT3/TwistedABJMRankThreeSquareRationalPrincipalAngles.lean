import AdS4CFT3.TwistedABJMRankThreeSquareRationalPhysicalPoint
import AdS4CFT3.TwistedABJMPrincipalNonresonance
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! # The rational square sample lies in the actual positive principal chamber
The first and last physical angles are exactly π/2 and π.
The middle two are positive first-quadrant arguments summing to
π/2, since their unit complex fugacities multiply to i. Thus
the exact rational polynomial fixture is a genuine balanced
positive principal physical chemical point, not an off-unit
analytic continuation of chemical parameters. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def rationalSquareAngleFraction:ℝ:=arg (rationalSquareY 1)/(2*Real.pi)
def rationalSquareAngles:Angles:=![1/4,rationalSquareAngleFraction,
  1/4-rationalSquareAngleFraction,1/2]

theorem rational_square_fraction_bounds:
    0<rationalSquareAngleFraction∧rationalSquareAngleFraction<1/4:=by
  have R:0<(rationalSquareY 1).re:=by
    norm_num [rationalSquareY,Complex.div_re,Complex.mul_re,Complex.normSq_apply,Complex.add_re]
  have H:0<(rationalSquareY 1).im:=by
    norm_num [rationalSquareY,Complex.div_im,Complex.mul_im,Complex.normSq_apply,Complex.add_im]
  have A:0<arg (rationalSquareY 1):=lt_of_le_of_ne (arg_nonneg_iff.mpr H.le)
    (fun E=>H.ne' (arg_eq_zero_iff.mp E.symm).2)
  have B:arg (rationalSquareY 1)<Real.pi/2:=
    (le_abs_self _).trans_lt (abs_arg_lt_pi_div_two_iff.mpr (Or.inl R))
  unfold rationalSquareAngleFraction
  refine ⟨div_pos A (by positivity),?_⟩
  apply (div_lt_iff₀ (by positivity : 0<2*Real.pi)).mpr
  linarith

theorem rational_square_angles_principal:principalAngles rationalSquareAngles:=by
  obtain ⟨A,B⟩:=rational_square_fraction_bounds
  constructor
  · intro a;fin_cases a <;>simp [rationalSquareAngles] <;>linarith
  · rw [Fin.sum_univ_four]
    simp [rationalSquareAngles]
    ring

theorem rational_square_phase_realization:phaseFugacity rationalSquareAngles=rationalSquareY:=by
  let θ:=rationalSquareAngles
  have E0:phaseFugacity θ 0=I:=by
    unfold phaseFugacity
    change Complex.exp ((2*(Real.pi:ℂ)*I)*((1/4:ℝ):ℂ))=I
    push_cast
    rw [show (2*(Real.pi:ℂ)*I)*(1/4)=((Real.pi:ℂ)/2)*I by ring,Complex.exp_pi_div_two_mul_I]
  have E1:phaseFugacity θ 1=rationalSquareY 1:=by
    unfold phaseFugacity
    change Complex.exp ((2*(Real.pi:ℂ)*I)*(rationalSquareAngleFraction:ℂ))=rationalSquareY 1
    unfold rationalSquareAngleFraction
    push_cast
    have P:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show (2*(Real.pi:ℂ)*I)*((arg (rationalSquareY 1):ℂ)/(2*(Real.pi:ℂ)))=
      (arg (rationalSquareY 1):ℂ)*I by field_simp [P]]
    have H:=norm_mul_exp_arg_mul_I (rationalSquareY 1)
    rw [rational_square_Y_unit,ofReal_one,one_mul] at H
    exact H
  have E3:phaseFugacity θ 3=(-1:ℂ):=by
    unfold phaseFugacity
    change Complex.exp ((2*(Real.pi:ℂ)*I)*((1/2:ℝ):ℂ))=-1
    push_cast
    rw [show (2*(Real.pi:ℂ)*I)*(1/2)=(Real.pi:ℂ)*I by ring,Complex.exp_pi_mul_I]
  have B:phaseFugacity θ 1*phaseFugacity θ 2=I:=by
    unfold phaseFugacity
    rw [←Complex.exp_add]
    change Complex.exp ((2*(Real.pi:ℂ)*I)*(rationalSquareAngleFraction:ℂ)+
      (2*(Real.pi:ℂ)*I)*((1/4-rationalSquareAngleFraction:ℝ):ℂ))=I
    push_cast
    rw [show (2*(Real.pi:ℂ)*I)*(rationalSquareAngleFraction:ℂ)+
      (2*(Real.pi:ℂ)*I)*(1/4-(rationalSquareAngleFraction:ℂ))=((Real.pi:ℂ)/2)*I by ring,
      Complex.exp_pi_div_two_mul_I]
  have C:rationalSquareY 1*rationalSquareY 2=I:=by
    apply Complex.ext <;> norm_num [rationalSquareY,Complex.mul_re,Complex.mul_im,Complex.div_re,
      Complex.div_im,Complex.normSq_apply,Complex.add_re,Complex.add_im]
  have E2:phaseFugacity θ 2=rationalSquareY 2:=by
    apply mul_left_cancel₀ (rational_square_nonzero 1)
    rw [←E1] at C
    rw [←E1,B,C]
  funext a;fin_cases a
  · exact E0
  · exact E1
  · exact E2
  · exact E3

#print axioms rational_square_phase_realization
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
