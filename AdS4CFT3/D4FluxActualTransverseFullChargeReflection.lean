import AdS4CFT3.D4FluxActualTransverseFullChargeSource
import AdS4CFT3.D4FluxActualHighestTransverseFourParentsEquiv

/-! # Actual transverse full-charge source and its opposite-charge Haar image

Select a full integer total Hopf charge in the genuine geometric
transverse coefficient kernel, using the actual vector slot read
and Fock weight. The true geometric reflection restricts to a
linear equivalence of these subspaces at q and −q. It thereby
identifies the precise complementary minimum-charge transverse
edge and its actual two signed physical Haar images with the
independently derived maximal-charge kernel, and provides full
opposite-charge rank symmetry before lens quotienting.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTransverseFullChargeReflection
open D4FluxActualTransverseSpinOppositeCharge (kernelReflect kernel_reflect_values)
open D4FluxActualCartesianVectorSpinReflection (actual_vector_charge_reverse mono_involution)
open D4FluxActualHighestSpinHaarEquivalence (spinChargedSpace)
open D4FluxActualHighestTransverseFourParentsMap (actualHighest actualHighest_mem)
open D4FluxActualHighestTransverseFourParentsEquiv (exact_actual_highest_rank)
open D4FluxActualVectorSpinContinuousCharge (vectorCharged vector_charge_iff)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged)
open D4FluxActualSpinVectorSlotCoordinates (readSlots readMono mono_read_formula)
open D4FluxActualTransverseRankFromScalarFischer (Kernel values coexactEquiv)
open D4FluxActualVectorSpinFiniteSource (transverseSource)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert TTmap TTmap_inj)
open D4FluxActualPositiveTransverseHaarRank (positiveTTmap positiveTTmap_inj)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

theorem exact_highest_identity (n:ℕ):fullSource false n ((n:ℤ)+3)=actualHighest n:=by
  ext w
  rw [fullSource_mem,actualHighest_mem]

theorem exact_lowest_rank (n:ℕ):
    Module.finrank ℂ (fullSource false n (-((n:ℤ)+3)))=
      4*(n+3).choose 3-(n+4).choose 3:=by
  rw [←(fullSourceReflection false n ((n:ℤ)+3)).finrank_eq,exact_highest_identity,exact_actual_highest_rank]

def toPhysicalFull (b:Bool) (p:ℕ) (q:ℤ):fullSource b p q→ₗ[ℂ]transverseSource b p:=
  (coexactEquiv b p).symm.toLinearMap.comp (Submodule.subtype (fullSource b p q))

theorem toPhysicalFull_inj (b:Bool) (p:ℕ) (q:ℤ):Function.Injective (toPhysicalFull b p q):=
  (coexactEquiv b p).symm.injective.comp Subtype.val_injective

def fullNegativeHaar (b:Bool) (p:ℕ) (q:ℤ):fullSource b p q→ₗ[ℂ]Hilbert:=
  (TTmap b p).comp (toPhysicalFull b p q)
def fullPositiveHaar (b:Bool) (p:ℕ) (q:ℤ):fullSource (!b) p q→ₗ[ℂ]Hilbert:=
  (positiveTTmap b p).comp (toPhysicalFull (!b) p q)

theorem negative_Haar_inj (b:Bool) (p:ℕ) (q:ℤ):Function.Injective (fullNegativeHaar b p q):=
  (TTmap_inj b p).comp (toPhysicalFull_inj b p q)
theorem positive_Haar_inj (b:Bool) (p:ℕ) (q:ℤ):Function.Injective (fullPositiveHaar b p q):=
  (positiveTTmap_inj b p).comp (toPhysicalFull_inj (!b) p q)

def actualNegativeFullReflect (b:Bool) (p:ℕ) (q:ℤ):
    LinearMap.range (fullNegativeHaar b p q)≃ₗ[ℂ]LinearMap.range (fullNegativeHaar b p (-q)):=
  (LinearEquiv.ofInjective (fullNegativeHaar b p q) (negative_Haar_inj b p q)).symm.trans
    ((fullSourceReflection b p q).trans
      (LinearEquiv.ofInjective (fullNegativeHaar b p (-q)) (negative_Haar_inj b p (-q))))

def actualPositiveFullReflect (b:Bool) (p:ℕ) (q:ℤ):
    LinearMap.range (fullPositiveHaar b p q)≃ₗ[ℂ]LinearMap.range (fullPositiveHaar b p (-q)):=
  (LinearEquiv.ofInjective (fullPositiveHaar b p q) (positive_Haar_inj b p q)).symm.trans
    ((fullSourceReflection (!b) p q).trans
      (LinearEquiv.ofInjective (fullPositiveHaar b p (-q)) (positive_Haar_inj b p (-q))))

theorem actual_lowest_signed_Haar_rank (n:ℕ):
    Module.finrank ℂ (LinearMap.range (fullNegativeHaar false n (-((n:ℤ)+3))))=
      4*(n+3).choose 3-(n+4).choose 3∧
    Module.finrank ℂ (LinearMap.range (fullPositiveHaar true n (-((n:ℤ)+3))))=
      4*(n+3).choose 3-(n+4).choose 3:=by
  rw [LinearMap.finrank_range_of_inj (negative_Haar_inj false n _),
    LinearMap.finrank_range_of_inj (positive_Haar_inj true n _)]
  exact ⟨exact_lowest_rank n,exact_lowest_rank n⟩

end D4FluxActualTransverseFullChargeReflection
#print axioms AdS4CFT3.D4FluxActualTransverseFullChargeReflection.actual_lowest_signed_Haar_rank
#print axioms AdS4CFT3.D4FluxActualTransverseFullChargeReflection.actualNegativeFullReflect
