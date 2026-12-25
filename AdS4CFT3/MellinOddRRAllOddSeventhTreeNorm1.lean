import AdS4CFT3.MellinOddRRAllOddUniversalTreeNormLadders
/-!
# Exact new seventh-shell free spinning Gram norm at charge 5

The original scalar norm and the universally calibrated six positive
Gamma ladders give the explicit finite-product ratio at this new shell.
No RR loop source, primary descendant, or numerical fit enters.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeNorm1
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFiniteTwistCutFrame (free)
open MellinOddKKSpinningFreeNorm (spin)
open MellinOddRRAllOddUniversalTreeNormLadders (normRatio relative ladder)
noncomputable section

def N (J:ℚ):ℚ:=655360*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 13)/(12597*(J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33))

theorem scalar:free 6 1=1744830464/2305935:=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.f,
    MellinOddKKFiniteTwistCutFrame.h,Nat.factorial,Nat.doubleFactorial]

theorem coefficient (J:ℕ):normRatio 6 1 J=N J:=by
  unfold normRatio
  rw [scalar]
  unfold relative ladder N
  norm_num [poch]
  field_simp (disch:=positivity) <;> ring

theorem exact (J:ℕ):spin 6 1 J=spin 0 0 J*N J:=by
  rw [MellinOddRRAllOddUniversalTreeNormLadders.exact 6 1 J (by decide),coefficient]

#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddSeventhTreeNorm1
