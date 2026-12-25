import AdS4CFT3.M2AllRankProtectedStressFourSpinorIdentification
import AdS4CFT3.M2AllRankProtectedStressRankTwoOPE
/-!
# Exact arbitrary-polarization rank-two stress four-point special case

The actual center-stripped rank-two relative source has the
full protected triplet Ward tensor with (s,b,c)=(12,64/5,0).
For arbitrary finite N≥2, any real short coefficient in a
Ward realization of the *entire* actual localized relative
box tensor vanishes exactly at N=2. The underlying CFT
identification of these localized operators remains the
named physical input, not an inferred general duality.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open M2AllRankOrdered M2FIRankTwo.Ordered
noncomputable section

theorem rank_two_exact_full_four (y:Fin 4→Spinor):
    fullUnitBox 2 y=projectedTripletWard (48/7) (2384/245) (256/49) y:=by
  rw [full_unit_box_ward (by decide:0<2),rank_two_full_OPE.1,
    rank_two_full_OPE.2.1,rank_two_full_OPE.2.2,projected_triplet_exact]

theorem rank_two_exact_relative_four (i:Fin 2) (y:Fin 4→Spinor):
    relativeUnitBox i y=projectedTripletWard 12 (64/5) 0 y:=by
  rw [relative_unit_box_ward (by decide:2≤2) i,rank_two_relative_OPE.1,
    rank_two_relative_OPE.2.1,rank_two_relative_OPE.2.2,projected_triplet_exact]

theorem relative_fourpoint_short_zero_iff_rank_two {N:ℕ} (H:2≤N)
    (i:Fin N) {s b ell:ℝ}
    (E:∀y:Fin 4→Spinor,relativeUnitBox i y=projectedTripletWard s b (ell^2) y):
    ell=0↔N=2:=
  physical_relative_Btwo_zero_iff_rank_two H ((relative_source_unique_Ward H i).1 E)

end
end AdS4CFT3.M2AllRankProtectedStressBounds
