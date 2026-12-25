import AdS4CFT3.TwistedABJMPrincipalDivisorSeparation
/-! # Generic principal angles exclude repeated fugacities within a doublet
On the positive principal simplex every angle lies between zero
and one. Equality of its physical exponential with another
therefore implies equality of the two real angles, because their
difference would be an integer strictly between −1 and 1.
The same integer-independence condition used in the finite
collision-word theorem rules out equality within either
chirality doublet. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem principal_phase_equal_implies_angle_equal {θ:Angles}(P:principalAngles θ)
    {a b:Fin 4}(E:phaseFugacity θ a=phaseFugacity θ b):θ a=θ b:=by
  let C:ℂ:=2*(Real.pi:ℂ)*I
  have K:C≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have S:Complex.exp (C*((θ a-θ b:ℝ):ℂ))=1:=by
    rw [Complex.ofReal_sub,mul_sub,Complex.exp_sub]
    change phaseFugacity θ a/phaseFugacity θ b=1
    rw [E,div_self (phaseFugacity_nonzero θ b)]
  obtain ⟨n,H⟩:=Complex.exp_eq_one_iff.mp S
  have D:((θ a-θ b:ℝ):ℂ)=(n:ℂ):=by
    apply mul_left_cancel₀ K
    change (2*(Real.pi:ℂ)*I)*_=(2*(Real.pi:ℂ)*I)*_
    linear_combination H
  have T:θ a-θ b=(n:ℝ):=by exact_mod_cast D
  have le(i:Fin 4):θ i≤1:=by
    rw [←P.2]
    exact single_le_sum (fun j _=>(P.1 j).le) (mem_univ i)
  have lo: -1<n:=by exact_mod_cast (show (-1:ℝ)<(n:ℝ) by linarith [le b,P.1 a])
  have hi:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith [le a,P.1 b])
  have Z:n=0:=by omega
  rw [Z,Int.cast_zero] at T
  exact sub_eq_zero.mp T

theorem generic_principal_doublets_distinct {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ):
    phaseFugacity θ 0≠phaseFugacity θ 1∧phaseFugacity θ 2≠phaseFugacity θ 3:=by
  constructor
  · intro E
    have H:=principal_phase_equal_implies_angle_equal P E
    have X:=A 1 (-1) 0 0 (by push_cast;linarith [H])
    omega
  · intro E
    have H:=principal_phase_equal_implies_angle_equal P E
    have S:=P.2
    rw [Fin.sum_univ_four] at S
    have X:=A 1 1 2 1 (by push_cast;linarith [H,S])
    omega

#print axioms generic_principal_doublets_distinct
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
