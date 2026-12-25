import AdS4CFT3.MellinOddRRAllOddSeventhCompactTreeGains
import AdS4CFT3.MellinOddRRAllOddSeventhCompactOpticalCriterion
/-!
# Seventh actual optical equality from three precise independent balances

The two still unfinished tree residue identities (p3q6 and
p5q5) are explicit hypotheses. The other five charge gains
remain their genuine original independently defined values.
The separate RR residue is the actual raw source minus its
twenty-seven actual ancestors. Equality to the candidate
tree sum is the third, independent balance. No gain is
inferred by imposing the loop/tree equality.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhCompactConditional
open Finset
open MellinOddKKAllDepthRelativePrimary (gain headRatio)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddRRAllOddUniversalTreeLeading (leadRatio)
open MellinOddRRAllOddUniversalTreeNormLadders (normRatio)
open MellinOddRRAllOddAllDepthRelativeTree (relative vertexRatio)
open MellinOddRRAllOddPrimaryRecurrence (solve)
open MellinOddRRAllOddTreeCut (prediction)
noncomputable section

def candidateGain (b l:ℕ):ℚ:=
  if b=0 then MellinOddKKSixthRadialChargeThreePrimaryData.gain (2*l:ℕ)
  else if b=1 then MellinOddKKFifthRadialChargeFivePrimaryData.gain (2*l:ℕ)
  else gain (2*b+3) (6-b) l

def candidateTree (l:ℕ):ℚ:=
  ∑b∈range 7,(gravity b/gravity 0*leadRatio b (2*l)*candidateGain b l)^2/
    normRatio 6 b (2*l)

def G3 (l:ℕ):Prop:=
  MellinOddRRAllOddSeventhCompactTreeGains.residue 3 6 l=
    headRatio 3 6 (2*l)*MellinOddKKSixthRadialChargeThreePrimaryData.gain (2*l:ℕ)

def G5 (l:ℕ):Prop:=
  MellinOddRRAllOddSeventhCompactTreeGains.residue 5 5 l=
    headRatio 5 5 (2*l)*MellinOddKKFifthRadialChargeFivePrimaryData.gain (2*l:ℕ)

def LoopBalance (l:ℕ):Prop:=
  MellinOddRRAllOddSeventhActualCompactResidue.residue l=
    headRatio 3 6 (2*l)*candidateTree l

theorem candidateGain_actual (l b:ℕ) (H3:G3 l) (H5:G5 l):
    gain (2*b+3) (6-b) l=candidateGain b l:=by
  unfold candidateGain
  split_ifs with B0 B1
  · subst b
    exact (MellinOddRRAllOddSeventhCompactTreeGains.p3_gain_iff l).2 H3
  · subst b
    exact (MellinOddRRAllOddSeventhCompactTreeGains.p5_gain_iff l).2 H5
  · rfl

theorem relative_given (l:ℕ) (H3:G3 l) (H5:G5 l):
    relative 6 l=candidateTree l:=by
  unfold relative candidateTree
  apply sum_congr rfl
  intro b hb
  unfold vertexRatio
  rw [candidateGain_actual l b H3 H5]

theorem seventh_given (l:ℕ) (H3:G3 l) (H5:G5 l) (B:LoopBalance l):
    solve 6 l=prediction 6 l:=by
  apply (MellinOddRRAllOddSeventhActualCompactResidue.seventh_iff l).2
  rw [relative_given l H3 H5]
  exact B

theorem physical_given (g:ℕ→ℕ→ℚ)
    (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (l:ℕ)
    (H3:G3 l) (H5:G5 l) (B:LoopBalance l):
    ((((g 0 l=prediction 0 l∧g 1 l=prediction 1 l∧g 2 l=prediction 2 l)∧
      g 3 l=prediction 3 l)∧g 4 l=prediction 4 l)∧g 5 l=prediction 5 l)∧g 6 l=prediction 6 l:=by
  have P:=MellinOddRRAllOddSixthShellOptical.physical g E l
  have T: g 6 l=prediction 6 l:=
    (MellinOddRRAllOddPrimaryRecurrence.inferred g E 6 l).trans
      (seventh_given l H3 H5 B)
  tauto

end
end AdS4CFT3.MellinOddRRAllOddSeventhCompactConditional
