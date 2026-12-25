import AdS4CFT3.MellinOddKKNearLowestShellReadout
import AdS4CFT3.MellinOddKKLowestWaveTrialTail
/-!
# Exact second-to-last ancestor offset of physical positive-spin rows

For l≥1 and q>i the next-to-last ancestor spin j=l+q−i−1
is still non-clipped. Its lowest-plus-two spin readout is
the all-depth formula just derived, with exact original head,
tree spin weight and absolute candidate conversion retained.
The scalar target l=0 is a genuinely clipped shell and not
covered by this reduction.
-/
namespace AdS4CFT3.MellinOddKKNearLowestTrialEndpoint
open Finset
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKRayTriangle (addTerms_range)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKRelativeSpinSource (spin weight_pos)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
open MellinOddKKNormalizedTrialRows (strip band)
open MellinOddKKNearLowestShellReadout (wave)
open MellinOddKKLowestWaveTrialTail (last)
noncomputable section

theorem relative_exact (p i j d:ℕ) (hp:1<(p:ℚ)) (D:0<d) (H:d≤j):
    relative p i j d (j-d+1)=wave (a₀ p+i) (2*j) d:=by
  have E:=MellinOddKKRelativePhysicalTransfer.factored p i j d (j-d+1) hp
  rw [MellinOddKKNearLowestShellReadout.actual p i j d hp H D] at E
  exact mul_left_cancel₀ (MellinOddKKUndividedWardScore.no_head_zero hp i (2*j)) E

def penultimate (g:ℕ→ℕ→ℚ) (p q l i:ℕ):ℚ:=
    let d:=q-i;let k:=d-1
    spin (a₀ p) (2*l) k*g i (l+k)*wave (a₀ p+i) (2*(l+k)) d

theorem penultimate_strip (g:ℕ→ℕ→ℚ) (p q l i:ℕ) (hp:1<(p:ℚ)) (L:0<l) (I:i<q):
    strip g p q l i (q-i-1) 1=penultimate g p q l i:=by
  unfold strip penultimate
  simp only [MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  have E:=relative_exact p i (l+(q-i-1)) (q-i) hp (by omega) (by omega)
  rw [show l+(q-i-1)-(q-i)+1=l by omega] at E
  rw [E]

theorem strip_split (g:ℕ→ℕ→ℚ) (p q l i:ℕ) (hp:1<(p:ℚ)) (L:0<l) (I:i<q):
    strip g p q l i 0 (q-i+1)=
      strip g p q l i 0 (q-i-1)+penultimate g p q l i+last g p q l i:=by
  rw [MellinOddKKLowestWaveTrialTail.strip_split g p q l i hp]
  have E:strip g p q l i 0 (q-i)=
      strip g p q l i 0 (q-i-1)+strip g p q l i (q-i-1) 1:=by
    have E:=MellinOddKKNormalizedTrialRows.strip_append g p q l i 0 (q-i-1) 1
    rw [Nat.zero_add,show q-i-1+1=q-i by omega] at E
    exact E
  rw [E,penultimate_strip g p q l i hp L I]

def interiorBand (g:ℕ→ℕ→ℚ) (p q l start n:ℕ):ℚ:=
  addTerms (fun i=>strip g p q l (start+i) 0 (q-(start+i)-1)) n

def nearTail (g:ℕ→ℕ→ℚ) (p q l start n:ℕ):ℚ:=
  addTerms (fun i=>penultimate g p q l (start+i)) n

theorem band_split (g:ℕ→ℕ→ℚ) (p q l start n:ℕ) (hp:1<(p:ℚ)) (L:0<l) (N:start+n≤q):
    band g p q l start n=interiorBand g p q l start n+
      nearTail g p q l start n+MellinOddKKLowestWaveTrialTail.closedTail g p q l start n:=by
  unfold band interiorBand nearTail MellinOddKKLowestWaveTrialTail.closedTail
  simp only [addTerms_range]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i hi
  have I:start+i<q:=by have:=mem_range.mp hi;omega
  exact strip_split g p q l (start+i) hp L I

def nearTrial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=
    MellinOddKKNormalizedTrialRows.source p q l-
      (interiorBand g p q l 0 q+nearTail g p q l 0 q+
        MellinOddKKLowestWaveTrialTail.closedTail g p q l 0 q)

theorem equivalent (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)) (L:0<l):
    MellinOddKKNormalizedTrialRows.trial g p q l=nearTrial g p q l:=by
  unfold MellinOddKKNormalizedTrialRows.trial nearTrial
  rw [band_split g p q l 0 q hp L (by omega)]

theorem absolute_certificate (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)) (L:0<l)
    (H:nearTrial (normalizeCandidate g p) p q l=normalizeCandidate g p q l):
    MellinOddKKClosedTrialRows.trial g p q l=g q l:=by
  apply MellinOddKKNormalizedCandidateBridge.absolute g p q l hp
  rwa [equivalent _ p q l hp L]

#print axioms band_split
#print axioms absolute_certificate
end
end AdS4CFT3.MellinOddKKNearLowestTrialEndpoint
