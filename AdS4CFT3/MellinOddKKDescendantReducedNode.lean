import AdS4CFT3.MellinOddKKDescendantMarkedShell
import AdS4CFT3.MellinOddKKHigherRowCertificate
/-!
# Executable descendant contraction with only the surviving column orders

The original radial prefactor, half-integer common denominator and
Barnes moments are reused. No fitted angular values enter this node.
Both negative beta numerators are cut off before summation using their
exact Pochhammer zero, so the small Newton nodes do not process the
discarded spin tail.
-/
namespace AdS4CFT3.MellinOddKKDescendantReducedNode
open Finset
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnReadout (two)
open MellinOddKKDescendantMarkedShell (contracted)
open MellinOddKKDescendantFourLegFactor (scale)
open MellinOddKKIntegerReplay (radial sum_range)
open MellinOddKKIntegerAngular (denom)
open MellinOddKKCompositionQuadrature (prune poch_neg_nat)
open MellinOddKKTriangularReplay (addTerms)
noncomputable section

def bin (M j k l:ℕ) (T P:ℚ) (m:ℕ):ℚ:=
  (j.choose k:ℚ)*((M-j).choose l:ℚ)*(-1:ℚ)^(j-k+l)*
    B T T k 0*B P (-(m:ℚ)) (M-j-l) (j-k)*B P (-(m:ℚ)) 0 l

theorem leg_dead (P:ℚ) (m n k:ℕ) (low:m<k):B P (-(m:ℚ)) n k=0:=by
  unfold B;rw [poch_neg_nat low,mul_zero,zero_div]

def two₀ (M j:ℕ) (T P:ℚ) (m:ℕ):ℚ:=
  addTerms (fun k=>if j-k≤m then addTerms (bin M j k · T P m) (min m (M-j)+1) else 0) (j+1)

theorem read_two (M j:ℕ) (T P:ℚ) (m:ℕ):two M j T P (-(m:ℚ))=two₀ M j T P m:=by
  unfold two two₀
  rw [sum_range];apply sum_congr rfl;intro k hk
  by_cases h:j-k≤m
  · rw [if_pos h,sum_range];apply prune _ (Nat.min_le_right ..)
    intro l hl hM;rw [leg_dead P m 0 l (by omega)]
    ring
  · rw [if_neg h];apply sum_eq_zero;intro l hl
    rw [leg_dead _ _ _ (j-k) (by omega)];ring

def d₀ (z:ℚ) (M n j:ℕ):ℚ:=
  addTerms (fun k=>(-1:ℚ)^(j-k)*(j.choose k:ℚ)*profile z M n k) (j+1)

def folded (M n:ℕ) (z T P:ℚ) (m:ℕ):ℚ:=
  addTerms (fun j=>(M.choose j:ℚ)*d₀ z M n j*two₀ M j T P m) (min M (2*n)+1)

theorem fold (M n:ℕ) (z T P:ℚ) (m:ℕ):
    contracted M n z T P (-(m:ℚ))=folded M n z T P m:=by
  simp only [contracted,folded,delta,d₀,sum_range,read_two]

def node (V:ℤ) (J d m:ℕ):ℚ:=
  if d=0 then MellinOddKKSingleSumPrimaryNode.fast V J m
  else
    let A:ℚ:=(V:ℚ)/2
    let u:ℚ:=((V:ℚ)-1)/2
    addTerms (fun r=>radial V J d r*(scale u A J r*
      folded (J-2*r) (d-r) (A+r) (u+r) (A+d+m) m/denom J r)) (min d (J/2)+1)

theorem original {V:ℤ} (hV:1<V) (J d m:ℕ):MellinOddKKIntegerReplay.node V J d m=node V J d m:=by
  unfold node;split_ifs with hd
  · subst d;exact MellinOddKKSingleSumPrimaryNode.exact hV J m
  unfold MellinOddKKIntegerReplay.node
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro r hr;rw [MellinOddKKDescendantMarkedShell.readout hV J d m r (by omega) (by omega)]
  rw [fold]

def block (p i J d n:ℕ):ℚ:=
  MellinOddKKBoundedNodeBank.sampled p i J d n (node ((p:ℤ)+4+2*i) J d)

theorem original_block (p i J d n:ℕ):MellinOddKKIntegerReplay.block p i J d n=block p i J d n:=by
  apply MellinOddKKBoundedNodeBank.original n _ rfl
  intro m _;exact original (by omega) J d m

#print axioms original
#print axioms original_block
end
end AdS4CFT3.MellinOddKKDescendantReducedNode
