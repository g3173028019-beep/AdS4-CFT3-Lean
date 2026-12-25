import AdS4CFT3.D4FluxActualCartanScalarHarmonicGeometry
import AdS4CFT3.D4FluxActualTensorHaarHarmonicLayers

/-! # Genuine scalar four-weight angular Hilbert multiplicities

The actual independent Cartan-sector harmonic source is
faithfully embedded in the true round-sphere Haar Hilbert
space. The previously computed exact scalar four-weight
multiplicity is therefore the dimension of the genuine
angular mode layer, without choosing a representation table.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarHaarRank
open D4FluxActualCartanScalarHarmonicGeometry (scalarCartesianCartan actual_scalar_cartan_rank)
open D4FluxActualCartanScalarShellCount (admissible)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarRep_injective_hom)
open D4FluxActualTensorVectorHarmonic (H_mem)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxRaritaActualPolynomialOps (P)
set_option backward.isDefEq.respectTransparency false

def cartanScalarRep (n:ℕ) (q:Fin 4→ℤ):scalarCartesianCartan n q→ₗ[ℂ]H 0:=
  scalarRep.comp (scalarCartesianCartan n q).subtype

theorem cartanScalarRep_inj (n:ℕ) (q:Fin 4→ℤ):Function.Injective (cartanScalarRep n q):=by
  intro f g E
  apply Subtype.ext
  exact scalarRep_injective_hom ((H_mem n _).mp f.2.1).1 ((H_mem n _).mp g.2.1).1 E

theorem true_scalar_Cartan_Haar_rank (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (LinearMap.range (cartanScalarRep n q))=
      if admissible n q then ((n-absWeight q)/2+2).choose 2 else 0:=by
  rw [LinearMap.finrank_range_of_inj (cartanScalarRep_inj n q),actual_scalar_cartan_rank]

end D4FluxActualCartanScalarHaarRank
#print axioms AdS4CFT3.D4FluxActualCartanScalarHaarRank.true_scalar_Cartan_Haar_rank
