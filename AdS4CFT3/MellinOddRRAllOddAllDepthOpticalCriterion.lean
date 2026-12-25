import AdS4CFT3.MellinOddKKAllDepthNormalizedPhysicalSpectrum
import AdS4CFT3.MellinOddRRAllOddAllDepthNormalizedSolve
import AdS4CFT3.MellinOddRRAllOddTreeCut
/-!
# Actual independent all-depth tree and loop optical comparison

Both sides are explicit finite physical recursion algorithms
at arbitrary odd twist and even spin, using independently
defined original source poles, actual Ward descendant waves,
and the original gravity vertex/Gram normalization. Their
remaining optical equality is a concrete rational identity
of the two independently calculated coefficients. We do not
assert this last identity at all orders from a finite shell
match. The criterion has no candidate-spectrum premise.
-/
namespace AdS4CFT3.MellinOddRRAllOddAllDepthOpticalCriterion
open Finset
open MellinOddRRAllOddPrimaryRecurrence (solve absHead head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddTreeCut (prediction vertex)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKSpinningFreeNorm (spin)
noncomputable section

def charge (b:ℕ):ℕ:=2*b+3

def computedVertex (r b l:ℕ):ℚ:=
  gravity b*(weight (a₀ (charge b:ℕ)) (2*l)*
    MellinOddKKAllDepthNormalizedPhysicalSpectrum.coefficient (charge b) (r-b) l/
      head₀ (charge b:ℕ) (r-b) (2*l))

theorem vertex_exact (r b l:ℕ):vertex r b l=computedVertex r b l:=by
  have H:1<((charge b:ℕ):ℚ):=by unfold charge;push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b]
  have C:((charge b:ℕ):ℚ)=2*(b:ℚ)+3:=by unfold charge;push_cast;ring
  unfold vertex computedVertex
  rw [←C,MellinOddKKAllDepthNormalizedPhysicalSpectrum.spectrum_exact _ _ _ H]

def tree (r l:ℕ):ℚ:=2*∑b∈range (r+1),(computedVertex r b l)^2/spin r b (2*l)

theorem tree_exact (r l:ℕ):prediction r l=tree r l:=by
  unfold prediction tree
  rw [show vertex r = computedVertex r by funext b l;exact vertex_exact r b l]

theorem optical_iff (r l:ℕ):solve r l=prediction r l ↔
    rawSpin 0 (2*l)*MellinOddRRAllOddAllDepthNormalizedSolve.coefficient r l=
      absHead r (2*l)*tree r l:=by
  rw [MellinOddRRAllOddAllDepthNormalizedSolve.solve_exact,tree_exact,
    div_eq_iff (head_pos r (2*l)).ne']
  rw [mul_comm (tree r l)]

theorem physical_iff (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (r l:ℕ):
    g r l=prediction r l ↔
      rawSpin 0 (2*l)*MellinOddRRAllOddAllDepthNormalizedSolve.coefficient r l=
        absHead r (2*l)*tree r l:=by
  rw [MellinOddRRAllOddPrimaryRecurrence.inferred g E]
  exact optical_iff r l

#print axioms tree_exact
#print axioms physical_iff
end
end AdS4CFT3.MellinOddRRAllOddAllDepthOpticalCriterion
