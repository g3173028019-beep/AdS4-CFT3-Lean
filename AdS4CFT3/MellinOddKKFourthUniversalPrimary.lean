import AdS4CFT3.MellinOddKKFourthMeshReplay
import AdS4CFT3.MellinOddKKFourthDegreeLedger
import AdS4CFT3.MellinOddKKFourthEdgeDrift
import AdS4CFT3.MellinOddKKPhysicalBlockRecovery
/-!
# Quartic primary and fourth charge derivative on the mixed 11D cut

The five new residuals are certified independently over the regular
charge ray. Transporting the already certified lower triangle gives all
fifteen weighted primaries q+l≤4. At odd charge p=2b+3 this determines
the fourth finite-shell edge difference and its independent bulk match
664/105. The claim concerns the stated normalized Einstein/contact
sector, not unweighted eigenoperators or all CFT correlators.
-/
namespace AdS4CFT3.MellinOddKKFourthUniversalPrimary
open Filter Real
open scoped Topology
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKFourthTriangle (table model scalar)
open MellinOddKKFourthDegreeLedger (cap)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTriangularReplay (proposed cell)
open MellinOddKKThirdEdgeShape (H1 H2 H3 thresholdStep contactStep)
open MellinOddKKFourthEdgeDrift (H4 stencil closed)
open MellinOddKKChargeValuation (oddCharge)
open MellinMixedKKInwardJets (h)
open MellinMixedKKAllEdgeOrders (ratio)
noncomputable section

theorem replayed {q l:ℕ} (e:q+l=4):Replays table q l (cap q+1) := by
  rcases q with _|_|_|_|_|q
  · obtain rfl:l=4:=by omega
    exact MellinOddKKFourthMeshReplay.spinEight
  · obtain rfl:l=3:=by omega
    exact MellinOddKKFourthMeshReplay.spinSix
  · obtain rfl:l=2:=by omega
    exact MellinOddKKFourthMeshReplay.spinFour
  · obtain rfl:l=1:=by omega
    exact MellinOddKKFourthMeshReplay.spinTwo
  · obtain rfl:l=0:=by omega
    exact MellinOddKKFourthMeshReplay.scalar
  · omega

theorem edge {p:ℚ} (hp:1<p) (q l:ℕ) (e:q+l=4):cell p (table p) q l=table p q l := by
  have H:=MellinOddKKFourthDegreeLedger.ledger e
  exact MellinOddKKHigherRowCertificate.on_ray model table MellinOddKKFourthTriangle.valuation
    q l (cap q+1) H.2 (H.1.trans_lt (Nat.lt_succ_self _)) (replayed e) hp

theorem complete {p:ℚ} (hp:1<p) (q l:ℕ) (d:q+l≤4):spectrum p q l=table p q l :=
  MellinOddKKHigherRowCertificate.advance p 3 (proposed p) (table p)
    (fun i j h=>MellinOddKKThirdUniversalPrimary.individual i j h hp)
    (MellinOddKKFourthTriangle.lower p) (edge hp) q l d

theorem scalar_exact {p:ℚ} (hp:1<p):spectrum p 4 0=scalar p:=complete hp 4 0 (by decide)

theorem inferred {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:MellinOddKKPhysicalBlockRecovery.Expansion p g) :
    g 4 0=(scalar p:ℝ) := by
  rw [MellinOddKKPhysicalBlockRecovery.recovery hp H,scalar_exact hp]

def converted (b:ℕ):ℚ:=
  spectrum (oddCharge b) 4 0*(thresholdStep b/contactStep b 3)*
    (thresholdStep ((b:ℚ)+1)/contactStep ((b:ℚ)+1) 2)*
    (thresholdStep ((b:ℚ)+2)/contactStep ((b:ℚ)+2) 1)*
    (thresholdStep ((b:ℚ)+3)/contactStep ((b:ℚ)+3) 0)

theorem shell_with_vertices (b:ℕ):converted b=H4 ((b:ℚ)+4):=by
  unfold converted
  rw [scalar_exact (by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]),oddCharge]
  exact MellinOddKKFourthEdgeDrift.transfer (Nat.cast_nonneg _)

def cft_difference (b:ℕ):ℚ:=
  let m:ℚ:=b+4
  (m+2)^4*(converted b-4*H3 m+6*H2 m-4*H1 m+1)

theorem exact_difference (b:ℕ):cft_difference b=stencil b:=by
  unfold cft_difference stencil;rw [shell_with_vertices]

theorem finite_drift (b:ℕ):cft_difference b=closed ((b:ℚ)+4):=
  (exact_difference b).trans (MellinOddKKFourthEdgeDrift.evaluated b)

theorem fourth_match :
    Tendsto (fun b=>(cft_difference b:ℝ)) atTop (𝓝 (664/105)) ∧
    Tendsto (fun x=>24*(ratio x/(7/8)-
      (1+(2/3)*h x+(7/15)*h x^2+(12/35)*h x^3))/h x^4) (𝓝[<] 1) (𝓝 (664/105)) := by
  simpa only [exact_difference] using MellinOddKKFourthEdgeDrift.bulk_and_stencil

#print axioms complete
#print axioms fourth_match
end
end AdS4CFT3.MellinOddKKFourthUniversalPrimary
