import AdS4CFT3.MellinOddKKPhysicalWardSpinBand
import AdS4CFT3.MellinOddKKAllSpinPhysicalLeadingColumn
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-!
# Evaluate a new physical Ward cell without replaying its angular nodes

All sums here are over the finitely surviving marked orders and
radial traces. The original Newton nodes have been analytically
integrated, including their nontrivial signs and normalization.
On the primary edge the closed unit-diagonal collinear column is
used. All arithmetic remains exact; no values are read from an
assumed loop completion or from higher rows of the source.
-/
namespace AdS4CFT3.MellinOddKKFastWardFiniteBand
open Finset
open MellinOddKKPhysicalWardSpinBand (projected physical evaluated)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKBarnesNewtonCoordinates (opposite)
open MellinOddKKChargeReadout (head₀ mag₀ source₀)
open MellinOddKKDescendantReducedNode (d₀)
open MellinOddKKMarkedSpinTriangle (outer)
open MellinOddKKDescendantFourLegFactor (scale)
open MellinOddKKIntegerReplay (radial sum_range)
open MellinOddKKIntegerAngular (denom)
open MellinOddKKTriangularReplay (addTerms)
noncomputable section

def jet (M D n:ℕ) (z T A:ℚ):ℚ:=
  addTerms (fun j=>if n<M-j then 0 else
    (M.choose j:ℚ)*d₀ z M D j*addTerms (outer A T M j · n) (j+1)*
      ((M-j).factorial*opposite A n (M-j))) (min M (2*D)+1)

theorem jet_exact (M D n:ℕ) (z T A:ℚ):jet M D n z T A=projected M D n z T A:=by
  simp only [jet,projected,MellinOddKKBandLimitedDescendant.coeff,d₀,
    MellinOddKKDescendantColumnMarker.delta,sum_range]

def block (p i J d n:ℕ):ℚ:=
  let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2;let u:=((V:ℚ)-1)/2
  if d=0 then head₀ p i J*kernel A J n
  else if n+2*d<J then 0 else
    head₀ p i J*mag₀ A J d*addTerms (fun r=>radial V J d r/denom J r*
      (scale u A J r*jet (J-2*r) (d-r) n (A+r) (u+r) (A+d))) (min d (J/2)+1)

theorem exact_block (p i J d n:ℕ):MellinOddKKIntegerReplay.block p i J d n=block p i J d n:=by
  unfold block;try dsimp only
  split_ifs with A G
  · subst d;exact MellinOddKKAllSpinPhysicalLeadingColumn.physical p i J n
  · rw [MellinOddKKIntegerReplay.block_exact];exact MellinOddKKPhysicalWardSpinBand.absent p i J d n G
  · rw [evaluated];simp only [physical,jet_exact,sum_range]

def strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):ℚ:=
  addTerms (fun j=>g i (k+j)*block p i (2*(k+j)) (q-i) (2*l)) n

theorem old_strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):
    MellinOddKKIndividualTraceStrips.strip g p q l i k n=strip g p q l i k n:=by
  simp only [strip,MellinOddKKIndividualTraceStrips.strip,MellinOddKKIndividualTraceStrips.product,exact_block]

def trial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=
  (source₀ p q (2*l)-addTerms (fun i=>strip g p q l i 0 (l+(q-i)+1)) q-
    strip g p q l q 0 l)/head₀ p q (2*l)

theorem source (g:ℕ→ℕ→ℚ) (p q l:ℕ):MellinOddKKHigherRowCertificate.trial g p q l=trial g p q l:=by
  simp only [MellinOddKKHigherRowCertificate.trial,trial,strip,exact_block,Nat.zero_add,Nat.sub_self]

#print axioms source
end
end AdS4CFT3.MellinOddKKFastWardFiniteBand
