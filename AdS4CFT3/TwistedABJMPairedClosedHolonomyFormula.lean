import AdS4CFT3.TwistedABJMExactlyFilledReciprocalIndex
import AdS4CFT3.TwistedABJMCompletePairedPhase
/-! # Rank-equals-level index as a closed Laurent function of physical fugacities
The microscopic answer has no root choices, determinants, or residual
quartet placeholder. On the regular reciprocal-pair chart only, it is
the kth power of a simple holonomy Laurent expression with its original
half-lift phase. A zero on an excluded divisor is not interpreted as a
computation of a collision-residue index. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Complex
variable {k:ℕ}[NeZero k]{ω a b τ:ℂ}

theorem rational_quartet_eliminated (a b τ:ℂ)(na:a≠0)(nb:b≠0)(nt:τ≠0):
    relativeMatter (reciprocalFlavor a b) τ⁻¹=
      ((1-τ*a)*(1-τ*b))^2/(τ^2*(a*b)):=by
  change ((τ⁻¹-a)*(τ⁻¹-b)*(1-a⁻¹*τ⁻¹)*(1-b⁻¹*τ⁻¹))/(τ⁻¹)^2=_
  field_simp [na,nb,nt] <;>ring

theorem entire_occupied_genus_three_fugacity_formula (w:IsPrimitiveRoot ω k)(hk:0<k)
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k):
    fullPairedSum w hk k na nb nt A B=
      (-1:ℂ)^(k^2)*(((1-τ*a^k)*(1-τ*b^k))^2/(τ^2*(a*b)^k))^k:=by
  rw [full_reciprocal_rank_equals_level_closed w hk na nb nt A B,
    rational_quartet_eliminated _ _ _ (pow_ne_zero k na) (pow_ne_zero k nb) nt,mul_pow a b]

theorem entire_compact_genus_three_magnitude (w:IsPrimitiveRoot ω k)(hk:0<k)
    (A:‖a‖=1)(B:‖b‖=1)(T:‖τ‖=1)(safeA:τ⁻¹≠a^k)(safeB:τ⁻¹≠b^k):
    ‖fullPairedSum w hk k (compact_fugacity_nonzero A) (compact_fugacity_nonzero B)
      (compact_fugacity_nonzero T) safeA safeB‖=(‖1-τ⁻¹/a^k‖^2*‖1-τ⁻¹/b^k‖^2)^k:=by
  rw [full_reciprocal_rank_equals_level_closed w hk,
    physical_normalized_quartet _ _ _ (by rw [norm_pow,A,one_pow]) (by rw [norm_pow,B,one_pow]) (by rw [norm_inv,T,inv_one])]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    pairedPositiveLink]

#print axioms entire_occupied_genus_three_fugacity_formula
end AdS4CFT3.Twisted.CyclicSector
