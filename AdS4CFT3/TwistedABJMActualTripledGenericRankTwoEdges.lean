import AdS4CFT3.TwistedABJMCyclicActualTransverseEdges

/-! # Generic actual mixed Fourier edge: centered four-letter slopes and mean correction

No antipodal pairing is imposed. At any unit physical fugacities let
p_a=normalizedLetter(Y,1)_a, q_a=(p_a r)^3, epsilon=(+,+,-,-),
h_a=3 epsilon_a q_a/(1-q_a), g_a=h_a+3 epsilon_a/2,
P_a=p_a^{-2}, K=3/2 sum epsilon_a P_a.

The exact actual modes are
 G0=sum g_a, r²G2=sum P_a g_a-K,
 G1=r²(sum conjugate(P_a) g_a+conjugate(K)).
The centered g have the natural anti-conjugate radial reciprocity;
constant K is independent of the edge/color. Both nonzero modes share
this same rank-two mean correction after the genuine r² diagonal gauge.
No sign of each generic letter slope or determinant estimate is assumed.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector
set_option backward.isDefEq.respectTransparency false

def orientationSign(a:Fin 4):ℂ:=if a.val<2 then 1 else -1

def physicalLetterPhase(Y:Flavors)(a:Fin 4):ℂ:=normalizedLetter Y 1 a

def rawLetterSlope (Y:Flavors)(r:ℂ)(a:Fin 4):ℂ:=
  orientationSign a*3*(normalizedLetter Y r a)^3/(1-(normalizedLetter Y r a)^3)

def centeredLetterSlope(Y:Flavors)(r:ℂ)(a:Fin 4):ℂ:=rawLetterSlope Y r a+(3/2:ℂ)*orientationSign a

def meanTwist(Y:Flavors)(a:Fin 4):ℂ:=((physicalLetterPhase Y a)⁻¹)^2

def meanCorrection(Y:Flavors):ℂ:=(3/2:ℂ)*∑a:Fin 4,orientationSign a*meanTwist Y a

theorem orientation_sign_sum: (∑a:Fin 4,orientationSign a)=0:=by
  norm_num [Fin.sum_univ_four,orientationSign]

theorem orientation_as_sum(f:Fin 4→ℂ):orientationDifference f=∑a:Fin 4,orientationSign a*f a:=by
  norm_num [orientationDifference,Fin.sum_univ_four,orientationSign]
  ring

theorem physical_letter_factor(Y:Flavors)(r:ℂ)(a:Fin 4):normalizedLetter Y r a=physicalLetterPhase Y a*r:=by
  fin_cases a <;>simp [normalizedLetter,physicalLetterPhase,div_eq_mul_inv,mul_comm]

theorem physical_letter_phase_unit(Y:Flavors)(U:∀a,‖Y a‖=1)(a:Fin 4):‖physicalLetterPhase Y a‖=1:=by
  fin_cases a <;>simp [physicalLetterPhase,normalizedLetter,norm_inv,U]

theorem physical_letter_phase_ne_zero(Y:Flavors)(U:∀a,‖Y a‖=1)(a:Fin 4):physicalLetterPhase Y a≠0:=
  norm_ne_zero_iff.mp (by rw [physical_letter_phase_unit Y U a];exact one_ne_zero)

theorem physical_fugacity_unit_ne_zero(Y:Flavors)(U:∀a,‖Y a‖=1)(a:Fin 4):Y a≠0:=
  norm_ne_zero_iff.mp (by rw [U a];exact one_ne_zero)

theorem mean_twist_conj(Y:Flavors)(U:∀a,‖Y a‖=1)(a:Fin 4):conj (meanTwist Y a)=(physicalLetterPhase Y a)^2:=by
  let p:=physicalLetterPhase Y a
  have P:conj p*p=1:=by rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,physical_letter_phase_unit Y U a,one_pow,Complex.ofReal_one]
  have E:conj p=p⁻¹:=by
    apply (mul_right_cancel₀ (physical_letter_phase_ne_zero Y U a))
    rw [P,inv_mul_cancel₀ (physical_letter_phase_ne_zero Y U a)]
  change conj ((p⁻¹)^2)=p^2
  rw [map_pow,←E,Complex.conj_conj]

theorem mean_correction_conj(Y:Flavors)(U:∀a,‖Y a‖=1):
    conj (meanCorrection Y)=(3/2:ℂ)*∑a:Fin 4,orientationSign a*(physicalLetterPhase Y a)^2:=by
  rw [meanCorrection,map_mul,map_sum]
  rw [show conj (3/2:ℂ)=(3/2:ℂ) by simp only [map_div₀,map_ofNat]]
  apply congrArg (fun z:ℂ=>(3/2:ℂ)*z)
  apply sum_congr rfl
  intro a _
  rw [map_mul,mean_twist_conj Y U]
  have H:conj (orientationSign a)=orientationSign a:=by unfold orientationSign;split_ifs <;>simp
  rw [H]

theorem generic_centered_sum(Y:Flavors)(r:ℂ):
    (∑a:Fin 4,centeredLetterSlope Y r a)=∑a:Fin 4,rawLetterSlope Y r a:=by
  simp only [centeredLetterSlope,sum_add_distrib,←mul_sum,orientation_sign_sum,mul_zero,add_zero]

theorem actual_generic_mode_zero {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(Y:Flavors)(U:∀a,‖Y a‖=1)(r:ℂ)
    (R:regular (powered 3 Y) (r^3)):
    microscopicCharacter ω Y 3 0 r=∑a:Fin 4,centeredLetterSlope Y r a:=by
  have H:microscopicCharacter ω Y 3 0 r=orientationDifference (fun a=>(3:ℂ)*(normalizedLetter Y r a)^3/(1-(normalizedLetter Y r a)^3)):=
    actual_transverse_pole_formula hω (by decide) Y r R (physical_fugacity_unit_ne_zero Y U) (0:Fin 3)
  rw [generic_centered_sum,H,orientation_as_sum]
  apply sum_congr rfl
  intro a _
  simp [rawLetterSlope]
  ring

theorem edge_mode_two_letter (Y:Flavors)(U:∀a,‖Y a‖=1)(r:ℂ)(a:Fin 4):
    r^2*(orientationSign a*((3:ℂ)*(normalizedLetter Y r a)^1/(1-(normalizedLetter Y r a)^3)))=
      meanTwist Y a*rawLetterSlope Y r a:=by
  rw [rawLetterSlope,physical_letter_factor,meanTwist]
  have B:=physical_letter_phase_ne_zero Y U a
  field_simp [B] <;>ring

theorem actual_generic_mode_two {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(Y:Flavors)(U:∀a,‖Y a‖=1)(r:ℂ)
    (R:regular (powered 3 Y) (r^3)):
    r^2*microscopicCharacter ω Y 3 2 r=(∑a:Fin 4,meanTwist Y a*centeredLetterSlope Y r a)-meanCorrection Y:=by
  have H:microscopicCharacter ω Y 3 2 r=orientationDifference (fun a=>(3:ℂ)*(normalizedLetter Y r a)^1/(1-(normalizedLetter Y r a)^3)):=
    actual_transverse_pole_formula hω (by decide) Y r R (physical_fugacity_unit_ne_zero Y U) (2:Fin 3)
  rw [H,orientation_as_sum,mul_sum]
  have E:(∑a:Fin 4,r^2*(orientationSign a*((3:ℂ)*(normalizedLetter Y r a)^1/(1-(normalizedLetter Y r a)^3))))=
    ∑a:Fin 4,meanTwist Y a*rawLetterSlope Y r a:=sum_congr rfl fun a _=>edge_mode_two_letter Y U r a
  rw [E]
  simp only [centeredLetterSlope,mul_add,sum_add_distrib,meanCorrection]
  have C:(∑a:Fin 4,meanTwist Y a*((3/2:ℂ)*orientationSign a))=(3/2:ℂ)*∑a:Fin 4,orientationSign a*meanTwist Y a:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  rw [C,add_sub_cancel_right]

theorem edge_mode_one_letter (Y:Flavors)(U:∀a,‖Y a‖=1)(r:ℂ)(a:Fin 4)
    (R:(normalizedLetter Y r a)^3≠1):
    orientationSign a*((3:ℂ)*(normalizedLetter Y r a)^2/(1-(normalizedLetter Y r a)^3))=
      r^2*(conj (meanTwist Y a)*(rawLetterSlope Y r a+3*orientationSign a)):=by
  rw [mean_twist_conj Y U,rawLetterSlope,physical_letter_factor]
  rw [physical_letter_factor] at R
  have R':1-physicalLetterPhase Y a^3*r^3≠0:=by simpa only [mul_pow] using sub_ne_zero.mpr R.symm
  field_simp [R',sub_ne_zero.mpr R.symm] <;>ring

theorem actual_generic_mode_one {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(Y:Flavors)(U:∀a,‖Y a‖=1)(r:ℂ)
    (R:regular (powered 3 Y) (r^3)):
    microscopicCharacter ω Y 3 1 r=r^2*((∑a:Fin 4,conj (meanTwist Y a)*centeredLetterSlope Y r a)+conj (meanCorrection Y)):=by
  have H:microscopicCharacter ω Y 3 1 r=orientationDifference (fun a=>(3:ℂ)*(normalizedLetter Y r a)^2/(1-(normalizedLetter Y r a)^3)):=
    actual_transverse_pole_formula hω (by decide) Y r R (physical_fugacity_unit_ne_zero Y U) (1:Fin 3)
  rw [H,orientation_as_sum]
  have E:(∑a:Fin 4,orientationSign a*((3:ℂ)*(normalizedLetter Y r a)^2/(1-(normalizedLetter Y r a)^3)))=
      ∑a:Fin 4,r^2*(conj (meanTwist Y a)*(rawLetterSlope Y r a+3*orientationSign a)):=by
    apply sum_congr rfl
    intro a _
    exact edge_mode_one_letter Y U r a (protected_letters_safe Y r R (physical_fugacity_unit_ne_zero Y U) a)
  rw [E,←mul_sum,mean_correction_conj Y U]
  apply congrArg (fun z:ℂ=>r^2*z)
  simp only [centeredLetterSlope,mul_add,sum_add_distrib,mean_twist_conj Y U]
  rw [mul_sum]
  have C:(∑a:Fin 4,(physicalLetterPhase Y a)^2*(3*orientationSign a))=
      (∑a:Fin 4,(physicalLetterPhase Y a)^2*((3/2:ℂ)*orientationSign a))+
      ∑a:Fin 4,(3/2:ℂ)*(orientationSign a*(physicalLetterPhase Y a)^2):=by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    ring
  rw [C,add_assoc]

end AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
#print axioms AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection.actual_generic_mode_one
#print axioms AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection.actual_generic_mode_two
