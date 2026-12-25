import AdS4CFT3.TwistedABJMGeneralEscapeResonance
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # Actual principal-chamber generic nonresonance at zero topological twist
Use angle fractions θ_a=Δ_a/(2π), all positive, summing to one.
If 1,θ_0,θ_1,θ_2 are rationally independent, any integer relation
among divisor phases has zero oriented degree. Hence the necessary
escape resonance of positive degree m cannot hold at τ=1, for any
rank or positive level. This hypothesis is a genuine generic angle
condition, not a claim about symmetric/rational chemical points. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

abbrev Angles:=Fin 4→ℝ
def phaseFugacity(θ:Angles):Flavors:=fun a=>Complex.exp ((2*(Real.pi:ℂ)*I)*(θ a:ℂ))
def principalAngles(θ:Angles):Prop:=(∀a,0<θ a)∧∑a:Fin 4,θ a=1
def integerIndependent(θ:Angles):Prop:=
  ∀a b c d:ℤ,(a:ℝ)*θ 0+(b:ℝ)*θ 1+(c:ℝ)*θ 2=(d:ℝ)→a=0∧b=0∧c=0∧d=0
def signedAngleMoment(θ:Angles)(e:Fin 4→ℤ):ℝ:=
  (e 0:ℝ)*θ 0+(e 1:ℝ)*θ 1-(e 2:ℝ)*θ 2-(e 3:ℝ)*θ 3

theorem phaseFugacity_nonzero(θ:Angles)(a:Fin 4):phaseFugacity θ a≠0:=Complex.exp_ne_zero _
theorem phaseFugacity_balanced {θ:Angles}(P:principalAngles θ):balanced (phaseFugacity θ):=by
  unfold balanced phaseFugacity
  rw [←Complex.exp_sum,←mul_sum,←Complex.ofReal_sum,P.2,Complex.ofReal_one,mul_one,Complex.exp_two_pi_mul_I]

theorem phase_exponentValue(θ:Angles)(e:Fin 4→ℤ):
    exponentValue (phaseFugacity θ) e=Complex.exp ((2*(Real.pi:ℂ)*I)*(signedAngleMoment θ e:ℂ)):=by
  let C:ℂ:=2*(Real.pi:ℂ)*I
  have F0:poleFactor (phaseFugacity θ) 0 ^ e 0=Complex.exp (C*(θ 0:ℂ)*(e 0:ℂ)):=by
    change Complex.exp (C*(θ 0:ℂ)) ^ e 0=_
    exact (Complex.exp_mul_intCast _ _).symm
  have F1:poleFactor (phaseFugacity θ) 1 ^ e 1=Complex.exp (C*(θ 1:ℂ)*(e 1:ℂ)):=by
    change Complex.exp (C*(θ 1:ℂ)) ^ e 1=_
    exact (Complex.exp_mul_intCast _ _).symm
  have F2:poleFactor (phaseFugacity θ) 2 ^ e 2=Complex.exp (-(C*(θ 2:ℂ))*(e 2:ℂ)):=by
    change (Complex.exp (C*(θ 2:ℂ)))⁻¹ ^ e 2=_
    rw [←Complex.exp_neg]
    exact (Complex.exp_mul_intCast _ _).symm
  have F3:poleFactor (phaseFugacity θ) 3 ^ e 3=Complex.exp (-(C*(θ 3:ℂ))*(e 3:ℂ)):=by
    change (Complex.exp (C*(θ 3:ℂ)))⁻¹ ^ e 3=_
    rw [←Complex.exp_neg]
    exact (Complex.exp_mul_intCast _ _).symm
  unfold exponentValue
  rw [Fin.prod_univ_four,F0,F1,F2,F3,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  unfold signedAngleMoment C
  push_cast
  ring

theorem phase_resonance_integer_moment(θ:Angles)(e:Fin 4→ℤ)(k:ℕ)
    (R:(exponentValue (phaseFugacity θ) e)^k=1):
    ∃n:ℤ,(k:ℝ)*signedAngleMoment θ e=(n:ℝ):=by
  rw [phase_exponentValue,←Complex.exp_natCast_mul] at R
  obtain ⟨n,H⟩:=Complex.exp_eq_one_iff.mp R
  have nz:2*(Real.pi:ℂ)*I≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have E:(k:ℂ)*(signedAngleMoment θ e:ℂ)=(n:ℂ):=by
    apply mul_right_cancel₀ nz
    linear_combination H
  exact ⟨n,by exact_mod_cast E⟩

theorem generic_resonant_degree_zero {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {k:ℕ}(hk:0<k){e:Fin 4→ℤ}(R:(exponentValue (phaseFugacity θ) e)^k=1):
    exponentDegree e=0:=by
  obtain ⟨n,H⟩:=phase_resonance_integer_moment θ e k R
  have T:=P.2
  rw [Fin.sum_univ_four] at T
  have E:((k:ℤ)*(e 0+e 3):ℤ)* (θ 0:ℝ)+((k:ℤ)*(e 1+e 3):ℤ)*(θ 1:ℝ)+
      ((k:ℤ)*(e 3-e 2):ℤ)*(θ 2:ℝ)=((n+(k:ℤ)*e 3:ℤ):ℝ):=by
    push_cast
    unfold signedAngleMoment at H
    linear_combination H+((k:ℝ)*(e 3:ℝ))*T
  have Z:=A ((k:ℤ)*(e 0+e 3)) ((k:ℤ)*(e 1+e 3)) ((k:ℤ)*(e 3-e 2)) (n+(k:ℤ)*e 3) E
  have kn:(k:ℤ)≠0:=by exact_mod_cast hk.ne'
  have l:= (mul_eq_zero.mp Z.1).resolve_left kn
  have m:= (mul_eq_zero.mp Z.2.1).resolve_left kn
  have r:= (mul_eq_zero.mp Z.2.2.1).resolve_left kn
  unfold exponentDegree
  rw [Fin.sum_univ_four];omega

theorem generic_principal_angle_nonresonance {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {k:ℕ}(hk:0<k)(N:ℕ):¬degreeResonance (phaseFugacity θ) 1 k N:=by
  rintro ⟨m,mp,_,e,D,R⟩
  rw [one_pow,one_mul] at R
  have H:=generic_resonant_degree_zero P A hk R
  have Z:(m:ℤ)=0:=D.symm.trans H
  exact mp.ne' (by exact_mod_cast Z)

#print axioms generic_principal_angle_nonresonance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
