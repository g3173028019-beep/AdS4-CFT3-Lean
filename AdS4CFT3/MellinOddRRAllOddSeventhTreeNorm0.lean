import AdS4CFT3.MellinOddRRAllOddUniversalTreeNormLadders
/-!
# Exact new seventh-shell free spinning Gram norm at charge 3

The original scalar norm and the universally calibrated six positive
Gamma ladders give the explicit finite-product ratio at this new shell.
No RR loop source, primary descendant, or numerical fit enters.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeNorm0
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFiniteTwistCutFrame (free)
open MellinOddKKSpinningFreeNorm (spin)
open MellinOddRRAllOddUniversalTreeNormLadders (normRatio relative ladder)
noncomputable section

def N (J:ℚ):ℚ:=4587520*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)/(46189*(J + 5)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33))

theorem scalar:free 6 0=939524096/194467185:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,
    MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]

theorem coefficient (J:ℕ):normRatio 6 0 J=N J:=by
  unfold normRatio
  rw [scalar]
  unfold relative ladder N
  norm_num [poch]
  field_simp (disch:=positivity) <;> ring

theorem exact (J:ℕ):spin 6 0 J=spin 0 0 J*N J:=by
  rw [MellinOddRRAllOddUniversalTreeNormLadders.exact 6 0 J (by decide),coefficient]

#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddSeventhTreeNorm0
