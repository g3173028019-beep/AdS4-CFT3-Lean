import AdS4CFT3.MellinOddKKAbsoluteLeadingFormula
import AdS4CFT3.MellinOddKKAllSpinSecondInward
/-!
# Certified all-spin initial data for the higher Ward recursion

The original q=0,1,2 physical primary coefficients have now
been solved independently at arbitrary even spin and every
integer physical charge p>1. Use these explicit initial values
instead of recursing through the first three radial towers or
looking up a finite candidate grid.
-/
namespace AdS4CFT3.MellinOddKKCertifiedInitialThreeTowers
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKAbsoluteLeadingFormula (closed)
open MellinOddKKFirstRadialPublishedFactor (published)
open MellinOddKKSecondRadialPrimaryHead (primaryGain)
noncomputable section

def initial (p q l:ℕ):ℚ:=
  let J:=2*l
  if q=0 then closed p J
  else if q=1 then closed p J*published J p
  else closed p J*primaryGain J p

theorem actual (p q l:ℕ) (hp:1<(p:ℚ)) (hq:q≤2):
    initial p q l=spectrum p q l:=by
  rcases (show q=0∨q=1∨q=2 by omega) with rfl|rfl|rfl
  · unfold initial;rw [if_pos rfl]
    exact (MellinOddKKAbsoluteLeadingFormula.actual p l hp).symm
  · unfold initial;rw [if_neg (by decide),if_pos rfl,
      MellinOddKKAllSpinFirstInward.actual p l hp,
      MellinOddKKAbsoluteLeadingFormula.actual p l hp]
  · unfold initial;rw [if_neg (by decide),if_neg (by decide),
      MellinOddKKAllSpinSecondInward.actual p l hp,
      MellinOddKKAbsoluteLeadingFormula.actual p l hp]

#print axioms actual
end
end AdS4CFT3.MellinOddKKCertifiedInitialThreeTowers
