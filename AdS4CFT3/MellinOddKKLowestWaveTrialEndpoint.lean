import AdS4CFT3.MellinOddKKLowestWaveClosedAllDepth
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-!
# All-depth lowest-wave attachment to the original physical trial

The exact non-clipped lower-spin transfer just proved applies to
the highest ancestor spin offset k=q−i of every physical radial
trial. Cancel only the genuine nonzero Ward head; then the
original normalized and absolute strip definitions retain their
unchanged candidate normalization and the closed lowest-weight
factor. No new physicality assumption about the candidate table
or interpolation from finite depths is introduced.
-/
namespace AdS4CFT3.MellinOddKKLowestWaveTrialEndpoint
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKLowestWaveClosedAllDepth (lowest)
open MellinOddKKNormalizedTrialRows (strip)
open MellinOddKKRelativeSpinSource (spin weight_pos)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
noncomputable section

/-- All branches, including the separately proved small-depth waves,
agree with the original analytic lowest transfer after factoring
the same nonzero physical Ward head. -/
theorem relative_exact (p i j d:ℕ) (hp:1<(p:ℚ)) (h:d≤j):
    relative p i j d (j-d)=lowest (2*j) d:=by
  have E:=MellinOddKKRelativePhysicalTransfer.factored p i j d (j-d) hp
  rw [MellinOddKKLowestWaveClosedAllDepth.actual p i j d hp h] at E
  exact mul_left_cancel₀ (MellinOddKKUndividedWardScore.no_head_zero hp i (2*j)) E

/-- The last offset of the original ancestor strip has precisely
j=l+q−i. Thus its transfer is non-clipped at every target l,
including the scalar edge. -/
theorem last_strip (g:ℕ→ℕ→ℚ) (p q l i:ℕ) (hp:1<(p:ℚ)):
    strip g p q l i (q-i) 1=
      spin (a₀ p) (2*l) (q-i)*g i (l+(q-i))*lowest (2*(l+(q-i))) (q-i):=by
  unfold strip
  simp only [MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  have E:=relative_exact p i (l+(q-i)) (q-i) hp (by omega)
  rw [show l+(q-i)-(q-i)=l by omega] at E
  rw [E]

/-- In the scalar row the falling factorial becomes an ordinary
factorial; this is exact at any radial depth. -/
theorem scalar_factor (d:ℕ):
    lowest (2*d) d=(-1:ℚ)^d*((2*d).factorial:ℚ)/
      ((d.factorial:ℚ)*poch (d+1/2) d):=by
  unfold lowest
  rw [Nat.descFactorial_self]
  push_cast
  rw [show (2:ℚ)*d+1/2-d=d+1/2 by ring]

/-- The same last offset in the original absolute trial, using
precisely its original candidate conversion and target weight. -/
theorem absolute_last (g:ℕ→ℕ→ℚ) (p q l i:ℕ) (hp:1<(p:ℚ)):
    MellinOddKKClosedTrialRows.strip g p q l i (q-i) 1=
    (spin (a₀ p) (2*l) (q-i)*normalizeCandidate g p i (l+(q-i))*
      lowest (2*(l+(q-i))) (q-i))*weight (a₀ p) (2*l):=by
  have W:weight (a₀ p) (2*l)≠0:=(weight_pos (by unfold a₀;linarith) _).ne'
  have E:=MellinOddKKNormalizedCandidateBandBridge.strip_scaled g p q l i (q-i) 1 hp
  rw [last_strip (normalizeCandidate g p) p q l i hp] at E
  exact (div_eq_iff W).mp E

#print axioms relative_exact
#print axioms last_strip
#print axioms absolute_last
end
end AdS4CFT3.MellinOddKKLowestWaveTrialEndpoint
