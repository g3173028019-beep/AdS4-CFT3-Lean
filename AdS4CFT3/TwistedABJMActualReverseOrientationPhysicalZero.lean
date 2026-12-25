import AdS4CFT3.TwistedABJMActualReverseOrientationFixedCancellation

/-! # Exact rank-general physical principal cancellation

At the symmetric physical angle point Δ_a=π/2,
Y_a=i and H_a=exp(iπ/4), choose the unit topological
fugacity τ=i^k (in particular τ=1 also works for every
even k). These are true fixed sources of the reverse
coherent map, and the physical half-lift product is −1.
For odd N and odd n₀+n₁, the complete original active
signed all-genus index is identically zero, not merely
asymptotically suppressed. No claim is made that every
such rank has a nonempty active spectrum.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def actualQuarterFlavor:Flavors:=fun _=>I
def actualQuarterHalfLift:Flavors:=fun _=>Complex.exp ((Real.pi:ℂ)/4*I)

theorem actual_quarter_flavor_unit:∀a,‖actualQuarterFlavor a‖=1:=fun _=>Complex.norm_I

theorem actual_quarter_flavor_balanced:balanced actualQuarterFlavor:=by
  unfold balanced actualQuarterFlavor
  rw [prod_const,card_univ,Fintype.card_fin,show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]
  norm_num

theorem actual_quarter_half_lift_valid:PhysicalHalfLift actualQuarterFlavor actualQuarterHalfLift:=by
  constructor
  · intro a
    unfold actualQuarterHalfLift actualQuarterFlavor
    rw [←Complex.exp_natCast_mul]
    change Complex.exp ((2:ℂ)*((Real.pi:ℂ)/4*I))=I
    rw [show (2:ℂ)*((Real.pi:ℂ)/4*I)=(Real.pi:ℂ)/2*I by ring,Complex.exp_pi_div_two_mul_I]
  · unfold actualQuarterHalfLift
    rw [prod_const,card_univ,Fintype.card_fin,←Complex.exp_natCast_mul]
    change Complex.exp ((4:ℂ)*((Real.pi:ℂ)/4*I))= -1
    rw [show (4:ℂ)*((Real.pi:ℂ)/4*I)=(Real.pi:ℂ)*I by ring,Complex.exp_pi_mul_I]

theorem actual_quarter_flavor_fixed:reverseCoherentFlavor actualQuarterFlavor=actualQuarterFlavor:=by
  funext a
  simp [actualQuarterFlavor,reverseCoherentFlavor]

theorem actual_quarter_half_lift_fixed:reverseCoherentHalfLift actualQuarterHalfLift=actualQuarterHalfLift:=by
  funext a
  unfold reverseCoherentHalfLift actualQuarterHalfLift
  rw [←Complex.exp_conj]
  simp only [map_mul,map_div₀,Complex.conj_ofReal,map_ofNat,Complex.conj_I]
  calc
    _=Complex.exp ((Real.pi:ℂ)/2*I)*Complex.exp ((Real.pi:ℂ)/4*(-I)):=by rw [Complex.exp_pi_div_two_mul_I]
    _=_:=by rw [←Complex.exp_add];congr 1;ring

theorem actual_quarter_tau_fixed(k:ℕ):reverseCoherentTau k (I^k)=I^k:=by
  unfold reverseCoherentTau
  rw [map_pow,Complex.conj_I,←mul_pow,neg_mul_neg,one_mul]

theorem actual_quarter_even_tau_fixed(k:ℕ)(K:Even k):reverseCoherentTau k 1=1:=by
  unfold reverseCoherentTau
  rw [map_one,mul_one,K.neg_one_pow]

theorem actual_quarter_exact_zero_index {N k:ℕ}(hk:0<k)(ON:Odd N)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(OF:Odd (n 0+n 1)):
    originalActiveAllGenusIndex g n Bn N k (I^k)
      (unit_chemical_ne_zero actual_quarter_flavor_unit) actual_quarter_flavor_balanced actualQuarterHalfLift=0:=by
  exact reverse_coherent_fixed_source_exact_cancellation hk
    (by rw [norm_pow,Complex.norm_I,one_pow]) actual_quarter_flavor_unit actual_quarter_flavor_balanced
    actual_quarter_half_lift_valid (actual_quarter_tau_fixed k) actual_quarter_flavor_fixed
    actual_quarter_half_lift_fixed g n Bn ON OF

theorem actual_quarter_even_level_zero_index {N k:ℕ}(hk:0<k)(K:Even k)(ON:Odd N)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(OF:Odd (n 0+n 1)):
    originalActiveAllGenusIndex g n Bn N k 1
      (unit_chemical_ne_zero actual_quarter_flavor_unit) actual_quarter_flavor_balanced actualQuarterHalfLift=0:=
  reverse_coherent_fixed_source_exact_cancellation hk (by simp) actual_quarter_flavor_unit actual_quarter_flavor_balanced
    actual_quarter_half_lift_valid (actual_quarter_even_tau_fixed k K) actual_quarter_flavor_fixed
    actual_quarter_half_lift_fixed g n Bn ON OF

#print axioms actual_quarter_exact_zero_index
#print axioms actual_quarter_even_level_zero_index
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
