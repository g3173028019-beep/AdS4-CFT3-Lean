import AdS4CFT3.D4FluxActualCartanScalarHaarRank
import AdS4CFT3.D4FluxActualScalarChargeCubicDictionary

/-! # Actual scalar lens rank at a fixed full four-plane orbital weight

The individual orbital imbalances add to the original
continuous Hopf integer weight. Thus a whole real scalar
Cartan harmonic layer survives the lens quotient precisely
when k divides its total character relative to the specified
equivariance. The genuine Haar scalar rank in that full
four-weight sector is the just-computed binomial count or
zero. This is more refined than the summed lens harmonic
multiplicity.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarLensHaarRank
open D4FluxActualCartanScalarHaarRank (cartanScalarRep_inj)
open D4FluxActualCartanScalarHarmonicGeometry (scalarCartesianCartan scalarCharacterSpace ScalarCartanCharacter true_scalar_character actual_scalar_cartan_rank)
open D4FluxActualCartanScalarShellCount (admissible)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualNullScalarCartanProjection (ScalarWeightSupport orbitWeight)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight planeMon_sum)
open D4FluxRaritaHopfPolynomialCharge (monoWeight)
open D4FluxActualSpinDeckDiracCovariance (same_sign)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualScalarChargeCubicDictionary (exact_actual_charge nonzero_charge_deck)
open D4FluxActualScalarCubicHopfSelection (Charged)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxActualTensorVectorHarmonic (H_mem)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarRep_injective_hom)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualNullCoframeTransform (polynomialInverse)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem orbit_sum_is_Hopf (e:Axis→₀ℕ):
    (∑a:Fin 4,orbitWeight e a)=polynomialWeight e:=by
  change (∑a:Fin 4,planeMonWeight a e)=_
  rw [planeMon_sum]
  unfold monoWeight polynomialWeight
  simp only [same_sign]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem scalar_total_actual_charge {q:Fin 4→ℤ} {f:P}
    (H:ScalarCartanCharacter q f):Charged (∑a:Fin 4,q a) f:=by
  apply (exact_actual_charge _ _).mpr
  intro e N
  have W:orbitWeight e=q:=(true_scalar_character q f).mp H e N
  rw [←orbit_sum_is_Hopf,W]

def scalarDeckSpace (k:ℕ) (m:ℤ):Submodule ℂ P where
  carrier:={f|polyRotate (angle k) f=phase m (angle k) • f}
  zero_mem':=by simp
  add_mem':=by intro u v U V;change polyRotate (angle k) (u+v)=_;rw [map_add,U,V,smul_add]
  smul_mem':=by intro a f F;change polyRotate (angle k) (a • f)=_;rw [map_smul,F,smul_comm]

def scalarCartanLens (n k:ℕ) (m:ℤ) (q:Fin 4→ℤ):Submodule ℂ P:=
  scalarCartesianCartan n q⊓scalarDeckSpace k m

theorem actual_cartan_scalar_lens_all_or_none (n k:ℕ) (hk:0<k) (m:ℤ) (q:Fin 4→ℤ):
    scalarCartanLens n k m q=if (k:ℤ)∣(∑a:Fin 4,q a)-m then scalarCartesianCartan n q else ⊥:=by
  by_cases Z:(k:ℤ)∣(∑a:Fin 4,q a)-m
  · rw [if_pos Z]
    apply le_antisymm inf_le_left
    intro f F
    refine ⟨F,?_⟩
    change polyRotate (angle k) f=phase m (angle k) • f
    have W:=scalar_total_actual_charge F.2
    rw [W (angle k),(deck_phase_iff hk _ _).mpr Z]
  · rw [if_neg Z]
    apply le_antisymm _ bot_le
    intro f F
    change f=0
    by_contra N
    have W:=scalar_total_actual_charge F.1.2
    exact Z ((nonzero_charge_deck hk W N).mp F.2)

def scalarLensRep (n k:ℕ) (m:ℤ) (q:Fin 4→ℤ):scalarCartanLens n k m q→ₗ[ℂ]H 0:=
  scalarRep.comp (scalarCartanLens n k m q).subtype

theorem scalarLensRep_inj (n k:ℕ) (m:ℤ) (q:Fin 4→ℤ):Function.Injective (scalarLensRep n k m q):=by
  intro f g E
  apply Subtype.ext
  exact scalarRep_injective_hom ((H_mem n _).mp f.2.1.1).1 ((H_mem n _).mp g.2.1.1).1 E

theorem true_scalar_cartan_lens_Haar_rank (n k:ℕ) (hk:0<k) (m:ℤ) (q:Fin 4→ℤ):
    Module.finrank ℂ (LinearMap.range (scalarLensRep n k m q))=
      if (k:ℤ)∣(∑a:Fin 4,q a)-m then
        if admissible n q then ((n-absWeight q)/2+2).choose 2 else 0 else 0:=by
  rw [LinearMap.finrank_range_of_inj (scalarLensRep_inj n k m q),actual_cartan_scalar_lens_all_or_none n k hk m q]
  by_cases Z:(k:ℤ)∣(∑a:Fin 4,q a)-m
  · rw [if_pos Z,if_pos Z,actual_scalar_cartan_rank]
  · rw [if_neg Z,if_neg Z,finrank_bot]

end D4FluxActualCartanScalarLensHaarRank
#print axioms AdS4CFT3.D4FluxActualCartanScalarLensHaarRank.true_scalar_cartan_lens_Haar_rank
