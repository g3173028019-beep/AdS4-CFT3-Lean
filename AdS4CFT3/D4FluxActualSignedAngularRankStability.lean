import AdS4CFT3.D4FluxActualSignedAngularFixedChargeBudget

/-! # Stabilization of the actual signed classical protected rank at fixed charge

The finite-rank parameter only bounds the number of actual
nonempty angular letters. The charge-sensitive budget shows
that for k≥2 the original fixed-(D,Q=kM) protected operator
space has already stabilized once the rank is at least
floor((D-(k-2)|M|)/2), with all finite-N labels preserved.
This is an exact restriction of the existing original
polynomial coefficient and angular collection bijections.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSignedAngularRankStability
open D4FluxActualABJMChiralSignedAngularCollections (AngularCollection exact_signed_angular_count)
open D4FluxActualABJMChiralSignedOrbitSector (signedSector)
open D4FluxActualSignedAngularFixedChargeBudget (actual_GNO_occupation_budget)
variable (k D:ℕ) (M:ℤ)

def criticalRank:ℕ:=(D-(k-2)*M.natAbs)/2

theorem actual_collection_card {N:ℕ} (hk:2≤k)
    (s:AngularCollection k D ((k:ℤ)*M) N):s.val.card≤criticalRank k D M:=by
  have E:=actual_GNO_occupation_budget hk s
  unfold criticalRank
  omega

def reindex {N L:ℕ} (hk:2≤k) (H:criticalRank k D M≤L)
    (s:AngularCollection k D ((k:ℤ)*M) N):AngularCollection k D ((k:ℤ)*M) L:=
  ⟨s.val,s.property.1,s.property.2.1,(actual_collection_card k D M hk s).trans H⟩

def stableAngularEquiv {N L:ℕ} (hk:2≤k) (HN:criticalRank k D M≤N)
    (HL:criticalRank k D M≤L):
    AngularCollection k D ((k:ℤ)*M) N≃AngularCollection k D ((k:ℤ)*M) L where
  toFun:=reindex k D M hk HL
  invFun:=reindex k D M hk HN
  left_inv s:=Subtype.ext rfl
  right_inv s:=Subtype.ext rfl

theorem actual_signed_rank_stable {N L:ℕ} (hk:2≤k)
    (HN:criticalRank k D M≤N) (HL:criticalRank k D M≤L):
    Module.finrank ℂ (signedSector N k D ((k:ℤ)*M))=
      Module.finrank ℂ (signedSector L k D ((k:ℤ)*M)):=by
  rw [exact_signed_angular_count,exact_signed_angular_count]
  exact Fintype.card_congr (stableAngularEquiv k D M hk HN HL)

end D4FluxActualSignedAngularRankStability
#print axioms AdS4CFT3.D4FluxActualSignedAngularRankStability.actual_signed_rank_stable
