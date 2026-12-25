import AdS4CFT3.TwistedABJMActualTripledComplementaryAngles

/-! # Non-equal physical complementary angles give distinct actual unit twists
The two original lifted upper fugacities squared have arguments
2(π-a)/3 and 2(π-c)/3 in (0,2π/3), so equality forces a=c,
not merely a congruence of nontrivial physical source phases. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary

theorem actual_complementary_phase_ne(a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)(E:a≠c):
    twistPhase (actualComplementaryB a c) 0≠twistPhase (actualComplementaryB a c) 1:=by
  intro H
  change Complex.exp (I*(((Real.pi-a)/3:ℝ):ℂ))^2=Complex.exp (I*(((Real.pi-c)/3:ℝ):ℂ))^2 at H
  rw [←Complex.exp_natCast_mul,←Complex.exp_natCast_mul] at H
  obtain ⟨m,M⟩:=Complex.exp_eq_exp_iff_exists_int.mp H
  have V:=congrArg Complex.im M
  simp [Complex.mul_im,Complex.mul_re] at V
  have L:-(1:ℝ)<(m:ℝ):=lt_of_mul_lt_mul_right (show -(1:ℝ)*(2*Real.pi)<(m:ℝ)*(2*Real.pi) by linarith [Real.pi_pos]) (by positivity)
  have R:(m:ℝ)<1:=lt_of_mul_lt_mul_right (show (m:ℝ)*(2*Real.pi)<1*(2*Real.pi) by linarith [Real.pi_pos]) (by positivity)
  have L':(-1:ℤ)<m:=by exact_mod_cast L
  have R':m<(1:ℤ):=by exact_mod_cast R
  have Z:m=0:=by omega
  rw [Z,Int.cast_zero,zero_mul] at V
  apply E
  linarith

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_complementary_phase_ne
