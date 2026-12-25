import AdS4CFT3.TwistedABJMActualTripledComplementarySlopeSign

/-! # The true chiral pair norm is bounded away from its phase wall
For q in the upper half plane, the exact identity
 |1-q²|²=(1-|q|²)²+4(Im q)²
bounds the real original slope by 3|q|/Im q. Substituting q=e^(t+iα)
gives the uniform-in-radius bound 3/sin α. This is used only for the
nonmatching pair after the color-dependent wall choice. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex
open AdS4CFT3.Twisted.CyclicSector

theorem actual_pair_denominator_im_lower(q:ℂ)(H:0≤q.im):2*q.im≤‖1-q^2‖:=by
  have I:Complex.normSq (1-q^2)=(1-Complex.normSq q)^2+4*q.im^2:=by
    simp only [pow_two,Complex.normSq_apply,Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.mul_im,
      Complex.one_re,Complex.one_im]
    ring
  rw [Complex.normSq_eq_norm_sq] at I
  nlinarith [sq_nonneg (1-Complex.normSq q),norm_nonneg (1-q^2)]

theorem actual_rational_pair_norm_upper(q:ℂ)(H:0<q.im):‖-6*q/(1-q^2)‖≤3*‖q‖/q.im:=by
  have D:=actual_pair_denominator_im_lower q H.le
  have P:0<‖1-q^2‖:=lt_of_lt_of_le (by positivity) D
  rw [norm_div,norm_mul,norm_neg,Complex.norm_ofNat]
  apply (div_le_div_iff₀ P H).mpr
  nlinarith [mul_le_mul_of_nonneg_right D (norm_nonneg q)]

theorem actual_complementary_pair_safe_norm(b:Fin 2→ℂ)(B:∀a,b a≠0)(r:ℂ)
    (R:regular (powered 3 (splitFugacity b)) (r^3))(a:Fin 2)(t α:ℝ)
    (E:(b a*r)^3=Complex.exp ((t:ℂ)+I*(α:ℂ)))
    (A:0<α)(A':α<Real.pi):
    ‖pairSlope b r a‖≤3/Real.sin α:=by
  have H:=split_pair_safe b B r R a
  rw [pairSlope,pairModePart,neutral_pair_formula _ H.1 H.2,E]
  have P:0<(Complex.exp ((t:ℂ)+I*(α:ℂ))).im:=by
    rw [Complex.exp_im]
    simp [Complex.mul_im,Real.sin_pos_of_pos_of_lt_pi A A',Real.exp_pos]
  apply (actual_rational_pair_norm_upper _ P).trans_eq
  rw [Complex.norm_exp,Complex.exp_im]
  simp [Complex.mul_im,Complex.mul_re]
  field_simp [Real.exp_ne_zero, (Real.sin_pos_of_pos_of_lt_pi A A').ne']

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.actual_complementary_pair_safe_norm
