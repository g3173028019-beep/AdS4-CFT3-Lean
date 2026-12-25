import AdS4CFT3.M2AllRankProtectedStressSpinorWardProjection
/-!
# Exact finite-rank source-to-protected four-point Ward tensor

Use the direct integrated three-cycle expression, normalize
by the corresponding genuine stress two-point coefficient,
and compare with the literal triplet projection. Both the
full and center-removed source agree for every polarization
with the reconstructed Ward triple. Conversely equality of
the full arbitrary-polarization array determines that triple
uniquely. This removes a separate crossing assumption at
the level of these defined localized box correlators, without
claiming a general finite-N SCFT/quantum-bulk duality or a
missing identification of differently defined Wick totals.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open M2AllRankOrdered M2FIRankTwo.Ordered
noncomputable section

theorem recovered_spinor_formula (g a:ℝ) (H:g≠0) (y:Fin 4→Spinor):
    spinorWard (8/g) ((8/3)*a/g^2) ((40/3)*a/g^2-32/g-16) y=
      (a:ℂ)/(2*(g:ℂ)^2)*traceFlavor y+4/(g:ℂ)*crossA y*crossC y:=by
  unfold spinorWard traceFlavor
  rw [←flavor_pluecker y]
  push_cast
  have E:(g:ℂ)≠0:=by exact_mod_cast H
  field_simp [E] <;>ring

def fullUnitBox (N:ℕ) (y:Fin 4→Spinor):ℂ:=fullBoxReadout N y/(G N:ℂ)^2
def relativeUnitBox {N:ℕ} (i:Fin N) (y:Fin 4→Spinor):ℂ:=
    relativeBoxReadout i y/(relativeG N:ℂ)^2

theorem full_unit_box_ward {N:ℕ} (H:0<N) (y:Fin 4→Spinor):
    fullUnitBox N y=spinorWard (stressSquared N) (shortPlusSquared N) (shortTwoSquared N) y:=by
  have G0:= (G_positive H).ne'
  have E:(G N:ℂ)≠0:=by exact_mod_cast G0
  unfold fullUnitBox stressSquared shortPlusSquared shortTwoSquared
  rw [full_box_readout,recovered_spinor_formula _ _ G0]
  field_simp [E] <;>ring

theorem relative_unit_box_ward {N:ℕ} (H:2≤N) (i:Fin N) (y:Fin 4→Spinor):
    relativeUnitBox i y=
      spinorWard (relativeStressSquared N) (relativePlusSquared N) (relativeTwoSquared N) y:=by
  have G0:= (relative_G_positive H).ne'
  have E:(relativeG N:ℂ)≠0:=by exact_mod_cast G0
  unfold relativeUnitBox relativeStressSquared relativePlusSquared relativeTwoSquared
  rw [relative_box_readout,recovered_spinor_formula _ _ G0]
  field_simp [E] <;>ring

theorem full_source_unique_Ward {N:ℕ} (H:0<N) {s b c:ℝ}:
    (∀y:Fin 4→Spinor,fullUnitBox N y=projectedTripletWard s b c y)↔WardValues N s b c:=by
  constructor
  · intro E
    apply spinor_Ward_injective
    intro y
    rw [←projected_triplet_exact,←full_unit_box_ward H]
    exact (E y).symm
  · intro W
    rcases W with ⟨rfl,rfl,rfl⟩
    intro y
    rw [full_unit_box_ward H,projected_triplet_exact]

theorem relative_source_unique_Ward {N:ℕ} (H:2≤N) (i:Fin N) {s b c:ℝ}:
    (∀y:Fin 4→Spinor,relativeUnitBox i y=projectedTripletWard s b c y)↔
      RelativeWardValues N s b c:=by
  constructor
  · intro E
    apply spinor_Ward_injective
    intro y
    rw [←projected_triplet_exact,←relative_unit_box_ward H i]
    exact (E y).symm
  · intro W
    rcases W with ⟨rfl,rfl,rfl⟩
    intro y
    rw [relative_unit_box_ward H,projected_triplet_exact]

end
end AdS4CFT3.M2AllRankProtectedStressBounds
