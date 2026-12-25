import AdS4CFT3.MellinOddRRAllOddSeventhCompactTreeResidue
import AdS4CFT3.MellinOddRRAllOddSeventhCompactOpticalCriterion
/-!
# Independent seventh matching theorem with exactly three displayed balances

The two proposed tree gain values may be arbitrary rational
values independently derived from their original tree source.
The proof requires each true tree residue to give its proposed
gain and requires the true RR residue to equal the resulting
true seven-charge tree square sum in absolute head units.
The five other physical tree gains remain original, not
independent assumptions. This separates the mathematical
conditional assembly from the unfinished named gain proofs.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhCompactGivenBalances
open Finset
open MellinOddKKAllDepthRelativePrimary (gain headRatio)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddRRAllOddUniversalTreeLeading (leadRatio)
open MellinOddRRAllOddUniversalTreeNormLadders (normRatio)
open MellinOddRRAllOddAllDepthRelativeTree (relative vertexRatio)
open MellinOddRRAllOddPrimaryRecurrence (solve)
open MellinOddRRAllOddTreeCut (prediction)
noncomputable section

def givenGain (v₃ v₅:ℚ) (b l:ℕ):ℚ:=
  if b=0 then v₃ else if b=1 then v₅ else gain (2*b+3) (6-b) l

def givenTree (v₃ v₅:ℚ) (l:ℕ):ℚ:=
  ∑b∈range 7,(gravity b/gravity 0*leadRatio b (2*l)*givenGain v₃ v₅ b l)^2/
    normRatio 6 b (2*l)

theorem gain_given (l b:ℕ) (v₃ v₅:ℚ)
    (H3:gain 3 6 l=v₃) (H5:gain 5 5 l=v₅):
    gain (2*b+3) (6-b) l=givenGain v₃ v₅ b l:=by
  unfold givenGain
  split_ifs with B0 B1
  · subst b;exact H3
  · subst b;exact H5
  · rfl

theorem tree_given (l:ℕ) (v₃ v₅:ℚ) (H3:gain 3 6 l=v₃) (H5:gain 5 5 l=v₅):
    relative 6 l=givenTree v₃ v₅ l:=by
  unfold relative givenTree
  apply sum_congr rfl
  intro b hb
  unfold vertexRatio
  rw [gain_given l b v₃ v₅ H3 H5]

theorem seventh_given (l:ℕ) (v₃ v₅:ℚ)
    (H3:MellinOddRRAllOddSeventhCompactTreeGains.residue 3 6 l=headRatio 3 6 (2*l)*v₃)
    (H5:MellinOddRRAllOddSeventhCompactTreeGains.residue 5 5 l=headRatio 5 5 (2*l)*v₅)
    (B:MellinOddRRAllOddSeventhActualCompactResidue.residue l=headRatio 3 6 (2*l)*givenTree v₃ v₅ l):
    solve 6 l=prediction 6 l:=by
  have A3:gain 3 6 l=v₃:=
    (MellinOddRRAllOddSeventhCompactTreeGains.gain_iff 3 6 l (by norm_num) v₃).2 H3
  have A5:gain 5 5 l=v₅:=
    (MellinOddRRAllOddSeventhCompactTreeGains.gain_iff 5 5 l (by norm_num) v₅).2 H5
  apply (MellinOddRRAllOddSeventhActualCompactResidue.seventh_iff l).2
  rw [tree_given l v₃ v₅ A3 A5]
  exact B

theorem physical_given (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g)
    (l:ℕ) (v₃ v₅:ℚ)
    (H3:MellinOddRRAllOddSeventhCompactTreeGains.residue 3 6 l=headRatio 3 6 (2*l)*v₃)
    (H5:MellinOddRRAllOddSeventhCompactTreeGains.residue 5 5 l=headRatio 5 5 (2*l)*v₅)
    (B:MellinOddRRAllOddSeventhActualCompactResidue.residue l=headRatio 3 6 (2*l)*givenTree v₃ v₅ l):
    g 6 l=prediction 6 l:=
  (MellinOddRRAllOddPrimaryRecurrence.inferred g E 6 l).trans (seventh_given l v₃ v₅ H3 H5 B)

end
end AdS4CFT3.MellinOddRRAllOddSeventhCompactGivenBalances
