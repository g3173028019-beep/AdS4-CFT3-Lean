import AdS4CFT3.TwistedABJMActualDeterminantCenterStabilizer
import AdS4CFT3.TwistedABJMActualCenterStabilizerWeightedSum
/-! # Quantitative determinant-order divisibility of physical center multiplicity

Let r be the order of a normalized actual relative determinant
label D, so r|k. Every actual diagonal center stabilizer
element must lie in the subgroup μ_{k/r}: its order d gives
D^(k/d)=1. Therefore |Stab| divides k/r, in addition to
the previously proven gcd(N,k) bound. The exact physical
equal-weight center orbit multiplicity (k/|Stab|) is a
multiple of r. This holds rank by rank without a free-action
or equal-population assumption. The primitive label r=k
recovers free center blocks. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N k:ℕ}{τ a:ℂ}{Y:Flavors}

theorem actual_fixed_center_root_in_det_order_subgroup(hk:0<k)(A:a^k=τ)
    (o:Quotient (activeWeylSetoid N k τ Y))(b:rootsOfUnity k ℂ)(F:b•o=o):
    (b.val:ℂ)^(k/orderOf (actualNormalizedRelativeDet a o))=1:=by
  let r:=orderOf (actualNormalizedRelativeDet a o)
  let d:=orderOf (b.val:ℂ)
  have rd:r∣k:=orderOf_dvd_of_pow_eq_one (actual_normalized_relative_det_root A o)
  have dd:d∣k:=orderOf_dvd_of_pow_eq_one (actual_center_root_phase b)
  have R:r∣k/d:=orderOf_dvd_of_pow_eq_one (actual_center_fixed_requires_det_smaller_order hk A o b F)
  have E:d*r∣k:=(Nat.dvd_div_iff_mul_dvd dd).mp R
  have D:d∣k/r:=(Nat.dvd_div_iff_mul_dvd rd).mpr (by simpa only [Nat.mul_comm] using E)
  exact orderOf_dvd_iff_pow_eq_one.mp D

theorem actual_center_stabilizer_card_dvd_det_reduced_level(hk:0<k)(A:a^k=τ)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    Nat.card (ActualCenterStabilizer o)∣k/orderOf (actualNormalizedRelativeDet a o):=by
  let G:=rootsOfUnity k ℂ
  let S:=ActualCenterStabilizer o
  let r:=orderOf (actualNormalizedRelativeDet a o)
  have rd:r∣k:=orderOf_dvd_of_pow_eq_one (actual_normalized_relative_det_root A o)
  have rp:0<r:=Nat.pos_of_dvd_of_pos rd hk
  have kp:0<k/r:=Nat.div_pos (Nat.le_of_dvd hk rd) rp
  have L:S.map G.subtype≤rootsOfUnity (k/r) ℂ:=by
    rintro _ ⟨b,hb,rfl⟩
    have F:b•o=o:=hb
    exact (mem_rootsOfUnity' (k/r) b.val).mpr (actual_fixed_center_root_in_det_order_subgroup hk A o b F)
  let e:=S.equivMapOfInjective G.subtype G.subtype_injective
  have D:=Subgroup.card_dvd_of_le L
  change Nat.card (S.map G.subtype)∣Nat.card (rootsOfUnity (k/r) ℂ) at D
  letI:NeZero (k/r):=⟨kp.ne'⟩
  rw [Complex.card_rootsOfUnity,←Nat.card_congr e.toEquiv] at D
  exact D

theorem actual_center_stabilizer_times_det_order_divides_level(hk:0<k)(A:a^k=τ)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    Nat.card (ActualCenterStabilizer o)*orderOf (actualNormalizedRelativeDet a o)∣k:=by
  have rd:orderOf (actualNormalizedRelativeDet a o)∣k:=
    orderOf_dvd_of_pow_eq_one (actual_normalized_relative_det_root A o)
  simpa only [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd rd).mp (actual_center_stabilizer_card_dvd_det_reduced_level hk A o)

theorem actual_det_order_divides_center_block_multiplicity(hk:0<k)(A:a^k=τ)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    orderOf (actualNormalizedRelativeDet a o)∣Nat.card (MulAction.orbit (rootsOfUnity k ℂ) o):=by
  let d:=Nat.card (ActualCenterStabilizer o)
  let r:=orderOf (actualNormalizedRelativeDet a o)
  have sd:d∣k:=⟨Nat.card (MulAction.orbit (rootsOfUnity k ℂ) o),by
    simpa only [Nat.mul_comm] using (actual_center_orbit_stabilizer_card hk o).symm⟩
  have D:d*r∣k:=actual_center_stabilizer_times_det_order_divides_level hk A o
  have E:r∣k/d:=(Nat.dvd_div_iff_mul_dvd sd).mpr D
  rw [actual_center_block_card_is_level_div_stabilizer hk o]
  exact E

#print axioms actual_center_stabilizer_card_dvd_det_reduced_level
#print axioms actual_det_order_divides_center_block_multiplicity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
