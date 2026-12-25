import AdS4CFT3.D4FluxActualHighestTransverseFourParentsEquiv

/-! # Exact physical lens multiplicity of the highest transverse spin edge

The actual maximal input even-Weyl transverse angular edge has
continuous total charge n+3. Its entire physical cyclic projection
is retained exactly if k divides n+3−m, independently of the
actual remaining choice of angular mode. Transfer the already
constructed actual four-positive-slot transverse syzygy and its
rank to both true signed physical transverse Haar images.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestTransverseSpinLensEdge
open D4FluxActualHighestTransverseFourParentsEquiv (exact_actual_highest_rank actualNegativeHighest actualPositiveHighest negative_highest_inj positive_highest_inj)
open D4FluxActualHighestTransverseFourParentsMap (actualHighest actualHighest_mem)
open D4FluxActualTransverseRankFromScalarFischer (values MonoVector)
open D4FluxActualVectorSpinContinuousCharge (vectorCharged all_deck_iff)
open D4FluxActualSpinVectorSlotCoordinates (spinVectorTurn physicalVectorSelected)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def topValues (n:ℕ) (w:actualHighest n):Axis→F:=values false n w.val.val

theorem topValues_inj (n:ℕ):Function.Injective (topValues n):=by
  intro u v H
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact congrFun H i

theorem topValues_zero (n:ℕ):topValues n 0=0:=rfl

theorem actual_top_charge (n:ℕ) (w:actualHighest n):
    vectorCharged ((n:ℤ)+3) (topValues n w):=
  (actualHighest_mem n _).mp w.2

theorem top_selected_iff (n k:ℕ) (hk:0<k) (m:ℤ) (w:actualHighest n):
    physicalVectorSelected k m (topValues n w)↔
      (k:ℤ)∣(n:ℤ)+3-m ∨ w=0:=by
  have Q:physicalVectorSelected k ((n:ℤ)+3) (topValues n w):=
    (all_deck_iff _ _).mp (actual_top_charge n w) k hk
  unfold physicalVectorSelected at Q ⊢
  rw [Q]
  by_cases H:w=0
  · subst w
    rw [topValues_zero]
    simp
  · have NZ:topValues n w≠0:=by
      intro E
      apply H
      apply topValues_inj n
      rw [topValues_zero]
      exact E
    rw [or_iff_left H,←deck_phase_iff hk]
    exact ⟨fun E=>smul_left_injective ℂ NZ E,fun E=>by rw [E]⟩

def lensHighest (n k:ℕ) (m:ℤ):Submodule ℂ (actualHighest n):=
  if (k:ℤ)∣(n:ℤ)+3-m then ⊤ else ⊥

theorem genuine_lens_selection (n k:ℕ) (hk:0<k) (m:ℤ) (w:actualHighest n):
    w∈lensHighest n k m↔physicalVectorSelected k m (topValues n w):=by
  rw [top_selected_iff n k hk m w]
  by_cases H:(k:ℤ)∣(n:ℤ)+3-m <;> simp [lensHighest,H]

def actualNegativeLens (n k:ℕ) (m:ℤ):lensHighest n k m→ₗ[ℂ]Hilbert:=
  (actualNegativeHighest n).comp (Submodule.subtype (lensHighest n k m))
def actualPositiveLens (n k:ℕ) (m:ℤ):lensHighest n k m→ₗ[ℂ]Hilbert:=
  (actualPositiveHighest n).comp (Submodule.subtype (lensHighest n k m))

theorem lens_highest_count (n k:ℕ) (m:ℤ):
    Module.finrank ℂ (lensHighest n k m)=
      if (k:ℤ)∣(n:ℤ)+3-m then 4*(n+3).choose 3-(n+4).choose 3 else 0:=by
  by_cases H:(k:ℤ)∣(n:ℤ)+3-m
  · rw [lensHighest,if_pos H,if_pos H,finrank_top,exact_actual_highest_rank]
  · rw [lensHighest,if_neg H,if_neg H,finrank_bot]

theorem actual_lens_signed_highest_count (n k:ℕ) (m:ℤ):
    let r:=if (k:ℤ)∣(n:ℤ)+3-m then 4*(n+3).choose 3-(n+4).choose 3 else 0
    Module.finrank ℂ (LinearMap.range (actualNegativeLens n k m))=r∧
    Module.finrank ℂ (LinearMap.range (actualPositiveLens n k m))=r:=by
  dsimp only
  have IN:Function.Injective (actualNegativeLens n k m):=
    (negative_highest_inj n).comp Subtype.val_injective
  have IP:Function.Injective (actualPositiveLens n k m):=
    (positive_highest_inj n).comp Subtype.val_injective
  rw [LinearMap.finrank_range_of_inj IN,LinearMap.finrank_range_of_inj IP,lens_highest_count]
  exact ⟨rfl,rfl⟩

end D4FluxActualHighestTransverseSpinLensEdge
#print axioms AdS4CFT3.D4FluxActualHighestTransverseSpinLensEdge.genuine_lens_selection
#print axioms AdS4CFT3.D4FluxActualHighestTransverseSpinLensEdge.actual_lens_signed_highest_count
