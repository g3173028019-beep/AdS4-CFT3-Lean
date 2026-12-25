import AdS4CFT3.TwistedABJMPrincipalNonresonance
import AdS4CFT3.TwistedABJMBoundedEscapeResonance
/-! # Generic principal nonresonance for any finite-order topological phase
The same degree-rigidity argument previously applied at τ=1
extends to any τ with τ^r=1, r>0. Raising the exact Cartan
resonance equation to this order removes τ and multiplies the
positive level by r. The generic principal chemical relation
then has degree zero, contradicting the positive collision or
escape degree. This implies the actual finite-box condition
without assuming τ=1 or Weyl distinctness. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape

theorem generic_principal_finite_order_nonresonance {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)(N:ℕ):
    ¬degreeResonance (phaseFugacity θ) τ k N:=by
  rintro ⟨m,mp,_,e,D,E⟩
  have H:=congrArg (fun x:ℂ=>x^r) E
  rw [one_pow,mul_pow,←pow_mul τ,Nat.mul_comm m r,pow_mul,T,one_pow,one_mul,←pow_mul] at H
  have Z:=generic_resonant_degree_zero P A (Nat.mul_pos hk hr) H
  have Z':(m:ℤ)=0:=D.symm.trans Z
  exact mp.ne' (by exact_mod_cast Z')

theorem generic_principal_finite_order_box_nonresonance {θ:Angles}
    (P:principalAngles θ)(A:integerIndependent θ){k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)(N:ℕ):
    ¬boundedDegreeResonance (phaseFugacity θ) τ k N:=
  fun H=>generic_principal_finite_order_nonresonance P A hk hr T N (bounded_resonance_is_resonance H)

#print axioms generic_principal_finite_order_box_nonresonance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
