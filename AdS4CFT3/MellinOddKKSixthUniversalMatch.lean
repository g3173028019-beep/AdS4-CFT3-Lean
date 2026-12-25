import AdS4CFT3.MellinOddKKSixthJoinedPrefix6
import AdS4CFT3.MellinOddKKSixthArchiveInputs
import AdS4CFT3.MellinOddKKFifthCompleteMatch
/-!
# Full sixth physical Ward triangle and independent sixth optical derivative

All 28 cells require only the designated finite row moments of a real
block expansion. The 11D optical limit was independently established
at the previous checkpoint; this bridge discharges its last dynamical
hypothesis with the actual, fully subtracted sixth scalar ray. The
conclusion is an edge derivative, not equivalence of angular laws.
-/
namespace AdS4CFT3.MellinOddKKSixthUniversalMatch
open Filter
open scoped Topology
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table scalar)
open MellinOddKKChargeValuation (oddCharge)
noncomputable section
theorem full {p:ℚ} (hp:1<p) {q l:ℕ} (d:q+l≤6):spectrum p q l=table p q l :=
  MellinOddKKSixthJoinedPrefix6.rows hp (MellinOddKKSixthArchiveInputs.known hp) d (by omega)
theorem real_full {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:MellinOddKKSixthFiniteSource.Expansion 6 p g)
    {q l:ℕ} (d:q+l≤6):g q l=(table p q l:ℝ) :=
  MellinOddKKSixthJoinedPrefix6.expanded hp (MellinOddKKSixthArchiveInputs.known hp) H d (by omega)
theorem fixed_shell (b:ℕ):MellinOddKKSixthEdgeForecast.measured b=MellinOddKKSixthEdgeForecast.closed ((b:ℚ)+6) :=by
  apply MellinOddKKSixthEdgeForecast.at_charge
  · exact full (MellinOddKKResolvedMixingInvariants.regular b) (q:=6) (l:=0) (by decide)
  · exact MellinOddKKFifthCompleteMatch.certified (b+1)
theorem independent_match :
    Tendsto (fun b=>(MellinOddKKSixthEdgeForecast.measured b:ℝ)) atTop (𝓝 (125520/1001)) ∧
    Tendsto MellinOddKKSixthEdgeForecast.optical (𝓝[<] 1) (𝓝 (125520/1001)) :=
  MellinOddKKFifthCompleteMatch.next_match fun b=>full (MellinOddKKResolvedMixingInvariants.regular b)
    (q:=6) (l:=0) (by decide)
#print axioms full
#print axioms independent_match
end
end AdS4CFT3.MellinOddKKSixthUniversalMatch
