import AdS4CFT3.D4FluxSpectatorRankStability
import AdS4CFT3.D4FluxMagneticGroundScaling
import AdS4CFT3.D4FluxIndexChargeConjugation

/-! # Isolated signed magnetic color at any embedding

The label of a single occupied color need not be represented by
the first slot, nor the ambient rank by a particular successor
arithmetic expression. Weyl relabelling and charge conjugation
transport the full lowest coefficient of a charge ±c in an
arbitrary slot to χ_{kc} of the corresponding flavor Cartan.
Padding such a one-color charge with zero slots is transparent
even when some pre-existing spectators are already zero. -/
noncomputable section
namespace AdS4CFT3.D4FluxPrimitiveColorEmbedding
open D4FluxNonabelianOrdinaryIndexShell (Flux)
open D4FluxNonabelianHolonomyShell (projected)
open D4FluxDisjointResidualColorBlocks (join l r left_flux right_flux same_left different)
open D4FluxRankTwoGroundCharacter (chi)
open D4FluxFirstMagneticIndexWindow (up)
open D4FluxMagneticGroundScaling (scale)
theorem padded_single {n:ℕ} (t:ℕ) (i:Fin n) (z:ℤ):join (Pi.single i z) (0:Flux t)=Pi.single (l t i) z := by
  funext j;obtain ⟨a,rfl⟩:=finSumFinEquiv.surjective j;rcases a with u|u
  · change join _ _ (l t u)= (Pi.single (l t i) z:Flux (n+t)) (l t u)
    rw [left_flux];simp [Pi.single_apply,same_left]
  · change join _ _ (r n u)= (Pi.single (l t i) z:Flux (n+t)) (r n u);rw [right_flux]
    simp [Pi.single_eq_of_ne (Ne.symm (different i u))]
theorem padded_zero (n t:ℕ):join (0:Flux n) (0:Flux t)=0:=by
  funext i;obtain ⟨a,rfl⟩:=finSumFinEquiv.surjective i;cases a <;>simp [join]
theorem positive {n:ℕ} (j:Fin n) (k c:ℕ) (C:0<c) (a b:ℂ):
    projected (k*c) k (Pi.single j (c:ℤ)) (Pi.single j (c:ℤ)) a b=chi (k*c) a := by
  cases n with
  | zero=>exact Fin.elim0 j
  | succ n=>
    let p:=Equiv.swap j (0:Fin (n+1))
    have E:Pi.single j (c:ℤ)=scale c (up n) ∘ p:=by
      funext i;by_cases h:i=j
      · subst i;simp [p,scale,up]
      · have ne:p i≠0:=by intro e;apply h;apply p.injective;simpa [p] using e
        simp [Function.comp_apply,scale,up,Pi.single_apply,ne,h]
    rw [E,D4FluxIndexWeylChamberIntegral.coefficients,D4FluxMagneticGroundScaling.single _ _ _ C]
theorem negative {n:ℕ} (j:Fin n) (k c:ℕ) (C:0<c) (a b:ℂ):
    projected (k*c) k (Pi.single j (-(c:ℤ))) (Pi.single j (-(c:ℤ))) a b=chi (k*c) b := by
  have E:(Pi.single j (-(c:ℤ)):Flux n)= -(Pi.single j (c:ℤ):Flux n):=by funext i;by_cases h:i=j <;>simp [Pi.single_apply,h]
  rw [E,D4FluxIndexChargeConjugation.fixed,positive _ _ _ C]
theorem both_at_any_embedding {n:ℕ} (t k c:ℕ) (j:Fin n) (C:0<c) (a b:ℂ):
    (projected (k*c) k (join (Pi.single j (c:ℤ)) (0:Flux t)) (join (Pi.single j (c:ℤ)) 0) a b,
     projected (k*c) k (join (Pi.single j (-(c:ℤ))) (0:Flux t)) (join (Pi.single j (-(c:ℤ))) 0) a b)=
     (chi (k*c) a,chi (k*c) b) := by
  rw [padded_single,padded_single,positive _ _ _ C,negative _ _ _ C]
end AdS4CFT3.D4FluxPrimitiveColorEmbedding
#print axioms AdS4CFT3.D4FluxPrimitiveColorEmbedding.both_at_any_embedding
