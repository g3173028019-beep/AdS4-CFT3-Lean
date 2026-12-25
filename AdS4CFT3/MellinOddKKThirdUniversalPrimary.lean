import AdS4CFT3.MellinOddKKThirdLowerReplay
import AdS4CFT3.MellinOddKKThirdUpperReplay
import AdS4CFT3.MellinOddKKThirdFingerprintContract
/-!
# Unconditional third radial primary and the cubic CFT/bulk edge match

The complete ten-cell triangle is now an exact identity at every
rational p>1. The proof uses certified pole envelopes plus exact,
degree-sufficient arithmetic replays of the actual dynamical equations.
It does not assume equality with the Euclidean normalization algorithm's
particular output pair. The CFT's third inward finite difference then
has the same limit 72/35 as the independently calculated 11D optical cut.
-/
namespace AdS4CFT3.MellinOddKKThirdUniversalPrimary
open Filter
open scoped Topology
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTriangularReplay (cell proposed consistentCell)
open MellinOddKKThirdDegreeLedger (cap)
open MellinOddKKThirdEdgeShape (thirdPrimary H1 H2 H3 cubicStencil thresholdStep contactStep)
open MellinOddKKThirdFingerprintContract (finiteCFT converted)
open MellinOddKKChargeValuation (oddCharge)

theorem samples (q l:ℕ) (h:q+l≤3) :
    ∀i:Fin (cap q l+1),consistentCell ((i.val:ℚ)+2) q l := by
  rcases q with _|_|_|_|q <;> rcases l with _|_|_|_|l
  all_goals first
    | exact MellinOddKKThirdLowerReplay.c00
    | exact MellinOddKKThirdLowerReplay.c01
    | exact MellinOddKKThirdLowerReplay.c02
    | exact MellinOddKKThirdLowerReplay.c10
    | exact MellinOddKKThirdLowerReplay.c11
    | exact MellinOddKKThirdLowerReplay.c20
    | exact MellinOddKKIntegerReplay.original_samples MellinOddKKThirdUpperReplay.spinSix
    | exact MellinOddKKIntegerReplay.original_samples MellinOddKKThirdUpperReplay.spinFour
    | exact MellinOddKKIntegerReplay.original_samples MellinOddKKThirdUpperReplay.spinTwo
    | exact MellinOddKKIntegerReplay.original_samples MellinOddKKThirdUpperReplay.scalar
    | omega

theorem individual (q l:ℕ) (h:q+l≤3) {p:ℚ} (hp:1<p) :
    cell p (proposed p) q l=proposed p q l := by
  have D:=MellinOddKKThirdDegreeLedger.ledger q l h
  exact MellinOddKKRayTriangle.all_charges q l (cap q l+1) D.2
    (D.1.trans_lt (Nat.lt_succ_self _)) (samples q l h) hp

theorem all_primaries {p:ℚ} (hp:1<p) (q l:ℕ) (h:q+l≤3) :
    spectrum p q l=proposed p q l :=
  MellinOddKKTriangularReplay.replay p 3 (proposed p)
    (fun q l bound=>individual q l bound hp) q l h

theorem scalar {p:ℚ} (hp:1<p):spectrum p 3 0=thirdPrimary p := all_primaries hp 3 0 (by decide)

theorem on_odd (b:ℕ):spectrum (oddCharge b) 3 0=thirdPrimary (oddCharge b):=
  scalar (by unfold oddCharge;linarith [(Nat.cast_nonneg b:0≤(b:ℚ))])

theorem exact_shell (b:ℕ):converted b=H3 ((b:ℚ)+3) := by
  unfold converted
  rw [on_odd,oddCharge]
  exact MellinOddKKThirdEdgeShape.third_row (Nat.cast_nonneg b)

theorem cubic_at_shell (b:ℕ):finiteCFT b=cubicStencil b := by
  unfold finiteCFT cubicStencil
  rw [exact_shell]

/-- Strongest form of the shared cubic derivative: CFT is a discrete
shell limit and the independent bulk term is a one-sided optical limit. -/
theorem matched :
    Tendsto (fun b=>(finiteCFT b:ℝ)) atTop (𝓝 (72/35)) ∧
    Tendsto (fun x=>6*(MellinMixedKKAllEdgeOrders.ratio x/(7/8)-
       (1+(2/3)*MellinMixedKKInwardJets.h x+
        (7/15)*(MellinMixedKKInwardJets.h x)^2))/(MellinMixedKKInwardJets.h x)^3)
      (𝓝[<] 1) (𝓝 (72/35)) := by
  simpa only [cubic_at_shell] using MellinOddKKThirdEdgeShape.convergences

#print axioms all_primaries
#print axioms matched
end AdS4CFT3.MellinOddKKThirdUniversalPrimary
