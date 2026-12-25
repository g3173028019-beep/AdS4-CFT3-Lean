import AdS4CFT3.TwistedABJMActualTripledGenericMeanVanishing
import AdS4CFT3.TwistedABJMActualTripledMixedSectorLift
import AdS4CFT3.TwistedABJMActualPrincipalExactPhaseCandidate

/-! # Physical generic mean term cannot vanish without a complementary lower-upper relation
For the actual balanced positive φ, the lifted squared inverse normalized
phases all have arguments in (-2π/3,0). Two lower twists therefore have
nonzero sum, and unit-pair matching forces φ₀+φ₂=π or φ₀+φ₃=π.
This excludes vanishing on genuine generic integer-independent sources.
It is not a claim that the nonzero mean term causes singularity. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection

def actualMixedTwistAngle(φ:Fin 4→ℝ)(a:Fin 4):ℝ:=if a.val<2 then 2*(φ a-Real.pi)/3 else -2*φ a/3

theorem actual_mixed_fugacity_unit(φ:Fin 4→ℝ)(a:Fin 4):
    ‖actualPhysicalAngleFugacity (actualTripledMixedAngles φ) a‖=1:=by
  rw [actualPhysicalAngleFugacity,Complex.norm_exp]
  simp

theorem actual_mixed_twist_phase(φ:Fin 4→ℝ)(a:Fin 4):
    meanTwist (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) a=
      Complex.exp (I*(actualMixedTwistAngle φ a:ℂ)):=by
  fin_cases a
  · change ((1/Complex.exp (I*(((φ 0+2*Real.pi)/3:ℝ):ℂ)))⁻¹)^2=Complex.exp (I*((2*(φ 0-Real.pi)/3:ℝ):ℂ))
    rw [one_div,inv_inv,←Complex.exp_natCast_mul]
    have H:(2:ℂ)*(I*(((φ 0+2*Real.pi)/3:ℝ):ℂ))=I*((2*(φ 0-Real.pi)/3:ℝ):ℂ)+(2:ℂ)*(Real.pi:ℂ)*I:=by push_cast;ring
    norm_num only [Nat.cast_ofNat]
    rw [H,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  · change ((1/Complex.exp (I*(((φ 1+2*Real.pi)/3:ℝ):ℂ)))⁻¹)^2=Complex.exp (I*((2*(φ 1-Real.pi)/3:ℝ):ℂ))
    rw [one_div,inv_inv,←Complex.exp_natCast_mul]
    have H:(2:ℂ)*(I*(((φ 1+2*Real.pi)/3:ℝ):ℂ))=I*((2*(φ 1-Real.pi)/3:ℝ):ℂ)+(2:ℂ)*(Real.pi:ℂ)*I:=by push_cast;ring
    norm_num only [Nat.cast_ofNat]
    rw [H,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  · change ((Complex.exp (I*(((φ 2+0)/3:ℝ):ℂ))*1)⁻¹)^2=Complex.exp (I*((-2*φ 2/3:ℝ):ℂ))
    rw [mul_one,←Complex.exp_neg,←Complex.exp_natCast_mul]
    congr 1
    push_cast;ring
  · change ((Complex.exp (I*(((φ 3+0)/3:ℝ):ℂ))*1)⁻¹)^2=Complex.exp (I*((-2*φ 3/3:ℝ):ℂ))
    rw [mul_one,←Complex.exp_neg,←Complex.exp_natCast_mul]
    congr 1
    push_cast;ring

theorem actual_mixed_twist_angle_range(φ:Fin 4→ℝ)(P:∀a,0<φ a∧φ a<Real.pi)(a:Fin 4):
    -(2*Real.pi/3)<actualMixedTwistAngle φ a∧actualMixedTwistAngle φ a<0:=by
  have H:=P a
  unfold actualMixedTwistAngle
  split_ifs <;>constructor <;>linarith [H.1,H.2]

theorem actual_mixed_twist_sum_ne_zero(φ:Fin 4→ℝ)(P:∀a,0<φ a∧φ a<Real.pi):
    meanTwist (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) 0+
    meanTwist (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) 1≠0:=by
  intro E
  let w:=Complex.exp (I*((Real.pi/3:ℝ):ℂ))
  have F(a:Fin 4):0<(w*meanTwist (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) a).re:=by
    rw [actual_mixed_twist_phase]
    unfold w
    rw [←Complex.exp_add,Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    have R:=actual_mixed_twist_angle_range φ P a
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [R.1,Real.pi_pos],by linarith [R.2,Real.pi_pos]⟩
  have G:=congrArg Complex.re (show w*meanTwist (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) 0+
    w*meanTwist (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) 1=0 by rw [←mul_add,E,mul_zero])
  rw [Complex.add_re,Complex.zero_re] at G
  linarith [F 0,F 1]

theorem actual_mixed_twist_injective_angle(φ:Fin 4→ℝ)(P:∀a,0<φ a∧φ a<Real.pi)(a b:Fin 4)
    (E:meanTwist (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) a=
      meanTwist (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) b):
    actualMixedTwistAngle φ a=actualMixedTwistAngle φ b:=by
  rw [actual_mixed_twist_phase,actual_mixed_twist_phase] at E
  have A:=actual_mixed_twist_angle_range φ P a
  have B:=actual_mixed_twist_angle_range φ P b
  have M:|(I*(actualMixedTwistAngle φ a:ℂ)).im-(I*(actualMixedTwistAngle φ b:ℂ)).im|<2*Real.pi:=by
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]
    exact abs_lt.mpr ⟨by linarith [A.1,A.2,B.1,B.2,Real.pi_pos],by linarith [A.1,A.2,B.1,B.2,Real.pi_pos]⟩
  simpa [Complex.mul_im] using actual_small_log_phase_exp_collision _ _ M E

theorem actual_mixed_mean_zero_implies_complement(φ:Fin 4→ℝ)(P:∀a,0<φ a∧φ a<Real.pi)
    (K:meanCorrection (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))=0):
    φ 0+φ 2=Real.pi∨φ 0+φ 3=Real.pi:=by
  have T:=mean_correction_zero_implies_match _ (actual_mixed_fugacity_unit φ) (actual_mixed_twist_sum_ne_zero φ P) K
  rcases T with H|H
  · left
    have E:=actual_mixed_twist_injective_angle φ P 0 2 H
    change 2*(φ 0-Real.pi)/3= -2*φ 2/3 at E
    linarith
  · right
    have E:=actual_mixed_twist_injective_angle φ P 0 3 H
    change 2*(φ 0-Real.pi)/3= -2*φ 3/3 at E
    linarith

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_mixed_mean_zero_implies_complement
