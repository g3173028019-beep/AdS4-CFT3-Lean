import AdS4CFT3.DibaryonLandauGround
import AdS4CFT3.ProjectiveLandauCore
/-! The entire lowest magnetic eigenspace and the boundary determinant
multiplet: one canonical pairing, not just a degeneracy. -/
noncomputable section
namespace AdS4CFT3.DibaryonLandauMatch
open ProjectiveLandauBasis ProjectiveLandauSpectrum DibaryonLandauGround
theorem ground_eq (N:ℕ):eigenspace N (6*(N:ℂ))=level N 0:=by
  simpa only [band,Nat.cast_zero,zero_mul,mul_zero,add_zero,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] using exact_eigenspace N 0
def sectionGround (N:ℕ):DibaryonSections.sectionSpace N≃ₗ[ℂ]eigenspace N (6*(N:ℂ)):=
  (restriction N).trans (LinearEquiv.ofEq _ _ (ground_eq N).symm)
def determinantPairing (N:ℕ):Module.Dual ℂ (eigenspace N (6*(N:ℂ)))≃ₗ[ℂ]DibaryonDeterminant.sector N:=
  (sectionGround N).dualMap.trans (DibaryonFlavor.dictionary N)
theorem degeneracy (N:ℕ):Module.finrank ℂ (eigenspace N (6*(N:ℂ)))=(N+3).choose 3:=by rw [ground_eq,ground_count]
theorem entire_spectrum (N:ℕ) (z:ℂ):¬HilbertResolvent.Regular (ProjectiveLandauCore.core N).closure z ↔
    ∃j:ℕ,z=(band N j:ℂ):=by rw [ProjectiveLandauCore.closure_eq,spectrum_exact]
end AdS4CFT3.DibaryonLandauMatch
#print axioms AdS4CFT3.DibaryonLandauMatch.determinantPairing
#print axioms AdS4CFT3.DibaryonLandauMatch.entire_spectrum
