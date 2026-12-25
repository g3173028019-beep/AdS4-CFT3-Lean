import AdS4CFT3.D4FluxActualCartanOrdinaryFischerSpaces
import AdS4CFT3.D4FluxActualHighestSpinLensEdge

/-! # Exact total Hopf projection of a genuine independent torus sector

All four doubled plane weights add to twice the original
continuous Hopf integer weight. Consequently a nonzero field
with prescribed independent characters has an even doubled
sum, and any such full Cartan sector either descends whole
to a specified lens character or is eliminated whole. This
identifies the actual geometric cyclic selection, not merely
a formal projection of a branching polynomial.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanHopfProjection
open D4FluxActualCartanOrdinaryFischerSpaces (cartanField coefficient_mem monoCartan)
open D4FluxActualSpinPlanePolynomialCharge (TorusCharged totalPlane2 total_plane_sum)
open D4FluxActualSpinNullCharacter (toNull cartEquiv)
open D4FluxActualSpinDeckDiracCovariance (same_character)
open D4FluxActualFermionCentralCharacter (character)
open D4FluxActualScalarSpinChargeCoupling (charged)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged coefficient_character)
open D4FluxActualHighestSpinLensEdge (selected_of_dvd unselected_zero)
open D4FluxActualSpinHarmonicDeckRank (deckField selectedField)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

theorem true_total_character {q:Fin 4→ℤ} {f:F}
    (H:f∈cartanField q) (r:ℤ) (E:∑a:Fin 4,q a=2*r):totalCharged r f:=by
  apply (coefficient_character r f).mpr
  intro c s e nz
  have h: TorusCharged q (toNull f):=(coefficient_mem q f).mp H
  have A:(∑a:Fin 4,totalPlane2 a c s e)=∑a:Fin 4,q a:=
    Finset.sum_congr rfl fun a _=>h a c s e nz
  rw [total_plane_sum,same_character,E] at A
  omega

theorem nonzero_cartan_sum_even {q:Fin 4→ℤ} {f:F} (H:f∈cartanField q) (N:f≠0):
    ∃r:ℤ,∑a:Fin 4,q a=2*r:=by
  have hn:toNull f≠0:=by
    intro E
    have J:cartEquiv.symm f=cartEquiv.symm 0:=by
      change toNull f=cartEquiv.symm 0
      rw [E,map_zero]
    exact N (cartEquiv.symm.injective J)
  have X:∃(c:Bool)(s:Ket)(e:Axis→₀ℕ),(toNull f c s).coeff e≠0:=by
    by_contra R
    push_neg at R
    apply hn
    funext c s
    ext e
    simpa using R c s e
  obtain ⟨c,s,e,nz⟩:=X
  refine ⟨character c s e,?_⟩
  have h:TorusCharged q (toNull f):=(coefficient_mem q f).mp H
  have A:(∑a:Fin 4,totalPlane2 a c s e)=∑a:Fin 4,q a:=
    Finset.sum_congr rfl fun a _=>h a c s e nz
  rw [total_plane_sum,same_character] at A
  exact A.symm

def cartanLens (b:Bool) (n k:ℕ) (q:Fin 4→ℤ) (m:ℤ):Submodule ℂ F:=
  monoCartan b n q⊓deckField k m

theorem true_cartan_lens_all_or_none (b:Bool) (n k:ℕ) (hk:0<k) (q:Fin 4→ℤ) (r m:ℤ)
    (E:∑a:Fin 4,q a=2*r):
    cartanLens b n k q m=if (k:ℤ)∣r-m then monoCartan b n q else ⊥:=by
  by_cases H:(k:ℤ)∣r-m
  · rw [if_pos H]
    apply le_antisymm inf_le_left
    intro f hf
    exact ⟨hf,selected_of_dvd hk (true_total_character hf.2 r E) H⟩
  · rw [if_neg H]
    apply le_antisymm _ bot_le
    intro f hf
    change f=0
    exact unselected_zero hk (true_total_character hf.1.2 r E) hf.2 H

theorem true_cartan_lens_rank (b:Bool) (n k:ℕ) (hk:0<k) (q:Fin 4→ℤ) (r m:ℤ)
    (E:∑a:Fin 4,q a=2*r):
    Module.finrank ℂ (cartanLens b n k q m)=if (k:ℤ)∣r-m then Module.finrank ℂ (monoCartan b n q) else 0:=by
  rw [true_cartan_lens_all_or_none b n k hk q r m E]
  by_cases Z:(k:ℤ)∣r-m
  · rw [if_pos Z,if_pos Z]
  · rw [if_neg Z,if_neg Z,finrank_bot]

end D4FluxActualCartanHopfProjection
#print axioms AdS4CFT3.D4FluxActualCartanHopfProjection.true_cartan_lens_rank
