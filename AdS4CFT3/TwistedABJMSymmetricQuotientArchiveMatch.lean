import AdS4CFT3.TwistedABJMSymmetricPointCollisionNeighborhood
import AdS4CFT3.TwistedABJMStrictPhysicalBoundary
import AdS4CFT3.TwistedFaedoFullArchiveOrbits
import AdS4CFT3.TwistedABJMCyclicArchivedFlavorHandle
/-! # Cross-period bridge to the exact two-orbit archive at equal angles
The independently checked scalar collision exclusion guarantees
that every matter-regular rank-two symmetric quotient zero at
k=1, τ=1 and Y=(I,I,I,I) is Weyl-distinct. The earlier exact
original physical archive classification then applies, and the
actual original genus-three handle is 192 at each such zero.
This yields strict matter-regular quotient-boundary exclusion
at the symmetric physical point. The equal point remains
finite-box radial resonant, so strict exclusion alone is not
invoked to assert local full-sum continuity there. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
open AdS4CFT3.Twisted.FaedoSphere
open AdS4CFT3.Twisted.AlgebraicBethe
open AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical

theorem symmetricChemical_eq_fourI:symmetricChemical=fourI:=rfl

theorem genuine_symmetric_quotient_original_regular(z:CoeffPoint 2)
    (R:configurationRegular symmetricChemical (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 symmetricChemical (coefficientMap z)=0):
    OriginalRegularVacuum 1 1 symmetricChemical z:=by
  have D:=matter_regular_Weyl_distinct_near_symmetric.self_of_nhds
  rw [symmetricPrincipalAngle_fugacity] at D
  obtain ⟨X,Z⟩:=D z R Q
  have ny:∀a,symmetricChemical a≠0:=fun _=>I_ne_zero
  have B:balanced symmetricChemical:=symmetricPrincipalAngle_fugacity ▸ phaseFugacity_balanced symmetricPrincipalAngle.property
  exact ⟨X,Z,R,zero_quotient_recovers_original ny B z R Q⟩

theorem symmetric_original_archive_regular {z:CoeffPoint 2}
    (V:OriginalRegularVacuum 1 1 symmetricChemical z):archiveVacuum z:=by
  refine ⟨?_,⟨V.1,V.2.1⟩,?_,?_⟩
  · rintro (i|j)
    · exact V.2.2.1.1 i
    · exact V.2.2.1.2.1 j
  · exact V.2.2.1.2.2
  · rintro (i|j)
    · exact V.2.2.2.1 i
    · exact V.2.2.2.2 j

theorem symmetric_quotient_genuine_handle_eq_192(z:CoeffPoint 2)
    (R:configurationRegular symmetricChemical (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 symmetricChemical (coefficientMap z)=0):
    handleElement 1 1 symmetricChemical (lowerTuple z) (upperTuple z)=192:=by
  have V:=genuine_symmetric_quotient_original_regular z R Q
  have A:=symmetric_original_archive_regular V
  rw [symmetricChemical_eq_fourI,genuine_archived_handle 1 1 fourI z (fun _=>I_ne_zero) A.2.2.1]
  exact every_original_weight A

theorem symmetric_quotient_strict_boundary_exclusion:
    strictPhysicalBoundaryExcluded 1 1 symmetricChemical:=by
  intro z R Q
  have V:=genuine_symmetric_quotient_original_regular z R Q
  have ny:∀a,symmetricChemical a≠0:=fun _=>I_ne_zero
  have B:balanced symmetricChemical:=symmetricPrincipalAngle_fugacity ▸ phaseFugacity_balanced symmetricPrincipalAngle.property
  have H:handleElement 1 1 symmetricChemical (lowerTuple z) (upperTuple z)≠0:=by
    rw [symmetric_quotient_genuine_handle_eq_192 z R Q]
    norm_num
  exact ⟨V.1,V.2.1,(actual_handle_nonzero_iff_quotient_det ny B V).mp H⟩

#print axioms symmetric_quotient_strict_boundary_exclusion
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
