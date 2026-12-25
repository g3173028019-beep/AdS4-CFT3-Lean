import AdS4CFT3.MellinOddRRAllOddLowSpinExact
import AdS4CFT3.MellinOddRRAllOddTreeRatio
import AdS4CFT3.MellinOddRRAllOddPrimaryRecurrence
/-!
# All-spin next-shell radial balance, before comparing coefficient units

The independent RR raw spin ratio has two genuine
depth-one ancestor subtractions, from spins J and J+2.
Their exact physical Ward transfers leave the same
rational quartic as the independent two-charge squared
tree-insertion sum, multiplied by the true Ward head ratio.
-/
namespace AdS4CFT3.MellinOddRRAllOddSecondShellBalance
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddRROddSevenTreeNormalization (shape)
open MellinOddRRAllOddPrimaryRecurrence (absHead norm)
noncomputable section

def shapeShift (J:ℚ):ℚ:=(J+1)*(2*J+7)*(2*J+9)/
    (64*(J+3)*(J+4)*(J+7))

def headRatio (J:ℚ):ℚ:=9*(J+2)*(2*J+7)/(112*(J+4)*(2*J+3))

theorem shape_shift (J:ℕ):shape (J+2)=shape J*shapeShift J:=by
  unfold shape shapeShift
  rw [append,append,pow_add]
  norm_num only [poch]
  push_cast
  have P:poch (3:ℚ) J≠0:=(positive (by norm_num) _).ne'
  field_simp [P] <;> ring

theorem head_ratio (J:ℕ):absHead 1 J=absHead 0 J*headRatio J:=by
  unfold absHead MellinOddRRAllOddPrimaryRecurrence.norm MellinOddKKChargeReadout.head₀
  rw [show 2*1+J=J+2 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem balance {J:ℚ} (H:0≤J):
    MellinOddRRAllOddLowSpinExact.ratio J-X (7/2) J-shapeShift J*Y (J+2)=
      headRatio J*MellinOddRRAllOddTreeRatio.ratio J:=by
  unfold MellinOddRRAllOddLowSpinExact.ratio MellinOddRRAllOddLowProjectorRatios.polynomial
    X Y shapeShift headRatio MellinOddRRAllOddTreeRatio.ratio MellinOddRRAllOddTreeRatio.polynomial
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity)
  ring_nf
  field_simp (disch:=positivity) <;> ring

#print axioms balance
end
end AdS4CFT3.MellinOddRRAllOddSecondShellBalance
