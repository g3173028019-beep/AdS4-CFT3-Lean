import AdS4CFT3.MellinOddKKNearLowestWaveClosedAllDepth
import AdS4CFT3.MellinOddKKNearLowestTrialEndpoint
/-!
# Closed penultimate ancestor term in the original positive-spin Ward trial

The already verified reduction of the last two spin offsets
used a three-observation finite readout for the penultimate
term. Replace only that readout by its newly proved complete
closed radial product. The remainder of the original trial,
candidate locality and final absolute equality are unchanged.
No angular or radial descendant sum remains in these two
ancestor factors. The clipped scalar penultimate is excluded.
-/
namespace AdS4CFT3.MellinOddKKNearLowestTrialClosedTail
open Finset
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKRayTriangle (addTerms_range)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKRelativeSpinSource (spin)
open MellinOddKKNormalizedTrialRows (strip band source trial)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
open MellinOddKKNearLowestWaveClosedAllDepth (wave)
noncomputable section

theorem wave_same {A:ℚ} (hA:1/2<A) (j e:ℕ) (H:e+1≤j):
    MellinOddKKNearLowestShellReadout.wave A (2*j) (e+1)=wave A (2*j) e:=by
  rw [←MellinOddKKNearLowestShellReadout.normalized hA j (e+1) H (by omega)]
  rw [show j-(e+1)+1=j-e by omega,MellinOddKKNearLowestWaveClosedAllDepth.normalized hA j e H]

def closedPenultimate (g:ℕ→ℕ→ℚ) (p q l i:ℕ):ℚ:=
  let e:=q-i-1
  spin (a₀ p) (2*l) e*g i (l+e)*wave (a₀ p+i) (2*(l+e)) e

theorem penultimate_exact (g:ℕ→ℕ→ℚ) (p q l i:ℕ)
    (hp:1<(p:ℚ)) (L:0<l) (I:i<q):
    MellinOddKKNearLowestTrialEndpoint.penultimate g p q l i=closedPenultimate g p q l i:=by
  unfold MellinOddKKNearLowestTrialEndpoint.penultimate closedPenultimate
  dsimp only
  rw [show q-i=q-i-1+1 by omega]
  have E:=wave_same (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]:
      1/2<a₀ (p:ℚ)+i) (l+(q-i-1)) (q-i-1) (by omega)
  -- Keep both original spin offsets syntactically at q−i−1.
  simp only [Nat.add_sub_cancel] 
  rw [E]

def closedBand (g:ℕ→ℕ→ℚ) (p q l start n:ℕ):ℚ:=
  addTerms (fun i=>closedPenultimate g p q l (start+i)) n

theorem band_exact (g:ℕ→ℕ→ℚ) (p q l start n:ℕ) (hp:1<(p:ℚ)) (L:0<l) (N:start+n≤q):
    MellinOddKKNearLowestTrialEndpoint.nearTail g p q l start n=closedBand g p q l start n:=by
  unfold MellinOddKKNearLowestTrialEndpoint.nearTail closedBand
  simp only [addTerms_range]
  apply sum_congr rfl;intro i hi
  exact penultimate_exact g p q l (start+i) hp L (by have:=mem_range.mp hi;omega)

def closedTrial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=
  source p q l-(MellinOddKKNearLowestTrialEndpoint.interiorBand g p q l 0 q+
    closedBand g p q l 0 q+MellinOddKKLowestWaveTrialTail.closedTail g p q l 0 q)

theorem trial_exact (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)) (L:0<l):
    trial g p q l=closedTrial g p q l:=by
  rw [MellinOddKKNearLowestTrialEndpoint.equivalent g p q l hp L]
  unfold MellinOddKKNearLowestTrialEndpoint.nearTrial closedTrial
  rw [band_exact g p q l 0 q hp L (by omega)]

theorem absolute_certificate (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)) (L:0<l)
    (H:closedTrial (normalizeCandidate g p) p q l=normalizeCandidate g p q l):
    MellinOddKKClosedTrialRows.trial g p q l=g q l:=by
  apply MellinOddKKNormalizedCandidateBridge.absolute g p q l hp
  rwa [trial_exact _ p q l hp L]

#print axioms absolute_certificate
end
end AdS4CFT3.MellinOddKKNearLowestTrialClosedTail
