import AdS4CFT3.MellinOddKKFiniteAncestorInverse
import AdS4CFT3.MellinOddRRAllOddAllDepthRelativeOpticalCriterion
/-!
# Independent bulk and CFT primary coefficients as actual finite contractions

The exact triangular inverse is instantiated twice with the
two original independent bare sources and true angular
descendant transfers. In both cases every iteration contracts
only permitted radial ancestors at allowed even spin.
This nonrecursive finite representation preserves their
different physical weight-shift factors and charge input.
It provides a second exact expression for the outstanding
all-order matching identity without assuming that identity.
-/
namespace AdS4CFT3.MellinOddRRAllOddDirectPhysicalAncestorContractions
open Finset
open MellinOddKKFiniteAncestorInverse (applyAncestor exactInverse solves)
open MellinOddKKAllDepthShortPhysicalTransfer (shortTransfer)
open MellinOddKKChargeReadout (a₀)
open MellinOddKKRelativeWeightShiftProducts (spinProduct)
open MellinOddRRAllOddFifthShellData (shapeProduct)
noncomputable section

def treeWeight (p q l i k:ℕ):ℚ:=
    spinProduct (a₀ p) (2*l:ℕ) k*shortTransfer (a₀ p+i) (2*(l+k)) (q-i) (2*l)

def rrWeight (r l i k:ℕ):ℚ:=
    shapeProduct (2*l:ℕ) k*shortTransfer (a₀ 3+i) (2*(l+k)) (r-i) (2*l)

theorem tree_relation (p q l:ℕ):
    MellinOddKKAllDepthNormalizedPhysicalSpectrum.coefficient p q l=
      MellinOddKKAllBarePoleCoefficients.normalized p q l-
        applyAncestor (treeWeight p) (MellinOddKKAllDepthNormalizedPhysicalSpectrum.coefficient p) q l:=by
  rw [MellinOddKKAllDepthNormalizedPhysicalSpectrum.coefficient]
  unfold applyAncestor treeWeight
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  exact mul_right_comm _ _ _

theorem rr_relation (r l:ℕ):
    MellinOddRRAllOddAllDepthNormalizedSolve.coefficient r l=
      MellinOddRRAllOddAllDepthNormalizedSolve.rawRatio r l-
        applyAncestor rrWeight MellinOddRRAllOddAllDepthNormalizedSolve.coefficient r l:=by
  rw [MellinOddRRAllOddAllDepthNormalizedSolve.coefficient]
  unfold applyAncestor rrWeight
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  exact mul_right_comm _ _ _

def tree (p q l:ℕ):ℚ:=
  exactInverse (treeWeight p) (MellinOddKKAllBarePoleCoefficients.normalized p) q l

def rr (r l:ℕ):ℚ:=
  exactInverse rrWeight MellinOddRRAllOddAllDepthNormalizedSolve.rawRatio r l

theorem tree_exact (p q l:ℕ):MellinOddKKAllDepthNormalizedPhysicalSpectrum.coefficient p q l=tree p q l:=
  solves (treeWeight p) (MellinOddKKAllBarePoleCoefficients.normalized p)
    (MellinOddKKAllDepthNormalizedPhysicalSpectrum.coefficient p) (tree_relation p) q l

theorem rr_exact (r l:ℕ):MellinOddRRAllOddAllDepthNormalizedSolve.coefficient r l=rr r l:=
  solves rrWeight MellinOddRRAllOddAllDepthNormalizedSolve.rawRatio
    MellinOddRRAllOddAllDepthNormalizedSolve.coefficient rr_relation r l

theorem treeSpectrum (p q l:ℕ) (hp:1<(p:ℚ)):
    MellinOddKKChargeReadout.spectrum p q l=
      MellinOddKKChargeReadout.spectrum p 0 l*
        (tree p q l/MellinOddKKAllDepthRelativePrimary.headRatio p q (2*l)):=by
  rw [MellinOddKKAllDepthRelativePrimary.actual p q l hp]
  unfold MellinOddKKAllDepthRelativePrimary.gain
  rw [tree_exact]

theorem rrSpectrum (r l:ℕ):
    MellinOddRRAllOddPrimaryRecurrence.solve r l=
      MellinOddRRAllOddRawSpinParity.rawSpin 0 (2*l)*rr r l/MellinOddRRAllOddPrimaryRecurrence.absHead r (2*l):=by
  rw [MellinOddRRAllOddAllDepthNormalizedSolve.solve_exact,rr_exact]

#print axioms treeSpectrum
#print axioms rrSpectrum
end
end AdS4CFT3.MellinOddRRAllOddDirectPhysicalAncestorContractions
