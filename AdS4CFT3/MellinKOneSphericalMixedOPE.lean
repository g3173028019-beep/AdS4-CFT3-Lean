import AdS4CFT3.MellinKOneOddMixedInversion
import AdS4CFT3.MellinKOnePublishedUnits
import AdS4CFT3.MellinSemishortLoop
import AdS4CFT3.MellinLongLoop
/-!
# All three complete spherical R|R⁴ OPE families from actual inversions

The unorbifolded mixed cut is the (appropriately rescaled) existing
k=2 even-twist cut plus the independent k=1 odd cut. At k=1 the latter
is obtained by integrating an elementary square-root discontinuity,
not by assigning the even-twist answer to it. The Legendre weight
identifying their two *regular* rational components is definitional;
the two original cuts and their integrations are not.
-/
namespace AdS4CFT3.MellinKOneSphericalMixedOPE
open Real
open MellinKOneOddMixedSpectrum (unitOne plusOdd semishortOdd gammaOdd)
open MellinKOneOddMixedInversion (protectedOdd semishortPhysical anomalousOdd)
noncomputable section

theorem regular {d:ℕ} (n:ℕ) (q:Fin d→ℚ):
    MellinOddKKHalfSpinProjection.shadow n q=MellinInversionTower.bb n q:=rfl

theorem plus_shadow (j:ℕ):plusOdd j=6*MellinProtectedTower.B j:=by
  change 6*MellinProtectedTower.pref (j+2)*MellinInversionTower.bb (j+2) MellinInversionIntegral.q=
    6*(MellinProtectedTower.pref (j+2)*MellinInversionTower.bb (j+2) MellinInversionIntegral.q)
  ring

theorem semishort_shadow (j:ℕ):semishortOdd j=6*MellinSemishortLoop.oddB j:=by
  unfold semishortOdd MellinKOneOddMixedSpectrum.semishortRhs
  rw [plus_shadow,plus_shadow]
  change ((3*MellinProtectedTower.pref (j+2)*MellinInversionTower.bb (j+2) MellinCrossedChannels.b₁-
    MellinSemishortLoop.left j*(6*MellinProtectedTower.B (j-1)))-3/4*(6*MellinProtectedTower.B (j+1)))/
    MellinSemishortLoop.mid j=6*MellinSemishortLoop.oddB j
  unfold MellinSemishortLoop.oddB MellinSemishortLoop.solve MellinSemishortLoop.rB
  ring

theorem long_shadow (j:ℕ):gammaOdd j=6*MellinLongLoop.B j:=by
  change 6*MellinLongLoop.normQ j*MellinInversionTower.bb (j+2) MellinCrossedChannels.b₃=
    6*(MellinLongLoop.normQ j*MellinInversionTower.bb (j+2) MellinCrossedChannels.b₃)
  ring

def assemble (even odd:ℝ):ℝ:=(2:ℝ)^(2/3:ℝ)*even+unitOne*odd
def sphericalPlus (j:ℕ):ℝ:=assemble (MellinProtectedTower.OPE j) (protectedOdd j)
def sphericalTwo (j:ℕ):ℝ:=assemble (MellinSemishortLoop.OPE j) (semishortPhysical j)
def sphericalLong (j:ℕ):ℝ:=assemble (MellinLongLoop.shift j) (anomalousOdd j)

theorem join (a b:ℚ):assemble (MellinProtectedLoop.scale*((a:ℝ)/π^2+(b:ℝ))) (6*(b:ℝ))=
    unitOne*(2*(a:ℝ)/π^2+8*(b:ℝ)):=by
  unfold assemble
  rw [←mul_assoc,show (2:ℝ)^(2/3:ℝ)*MellinProtectedLoop.scale=2*unitOne from
    MellinKOneOddMixedSpectrum.vertex_units]
  ring

/-- Even ℓ is the physical subsector. The equality of the underlying
integer-spin integral actually holds throughout its convergence range. -/
theorem spherical_protected (j:ℕ) (range:4≤j):sphericalPlus j=
    unitOne*(2*(MellinProtectedTower.A j:ℝ)/π^2+8*(MellinProtectedTower.B j:ℝ)):=by
  unfold sphericalPlus
  rw [MellinProtectedTower.all_spins j range,MellinKOneOddMixedInversion.plus_actual j range,plus_shadow]
  push_cast
  exact join _ _

/-- Odd ℓ is physical in the [0120] mixing equation. The parities of
the two protected neighbours are consequently even. -/
theorem spherical_semishort (j:ℕ) (range:5≤j):sphericalTwo j=
    unitOne*(2*(MellinSemishortLoop.oddA j:ℝ)/π^2+8*(MellinSemishortLoop.oddB j:ℝ)):=by
  unfold sphericalTwo
  rw [MellinSemishortLoop.all_spins j range,MellinKOneOddMixedInversion.semishort_actual j range,semishort_shadow]
  push_cast
  exact join _ _

/-- The Γ shift requires the GFFT normalization, not the protected
prefactor. The two are not silently interchanged. -/
theorem spherical_anomalous (j:ℕ) (range:6≤j):sphericalLong j=
    unitOne*(2*(MellinLongLoop.A j:ℝ)/π^2+8*(MellinLongLoop.B j:ℝ)):=by
  unfold sphericalLong
  rw [MellinLongLoop.all_spins j range,MellinKOneOddMixedInversion.gamma_actual j range,long_shadow]
  push_cast
  exact join _ _
#print axioms spherical_anomalous
end
end AdS4CFT3.MellinKOneSphericalMixedOPE
