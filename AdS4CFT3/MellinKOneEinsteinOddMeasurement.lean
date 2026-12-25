import AdS4CFT3.MellinKOneEinsteinOddSource
import AdS4CFT3.MellinKOneOddMixedInversion
/-!
# Pure R|R odd-sector inversion, versus the two printed normalizations

The one-loop tree OPE/derivative corrections are unchanged by the
orbifold at the pure Einstein order. Only the *additional* odd crossed
cut enters below. First invert its actual shape; then compare the two
printed γ values after restoring the previous k=2 result. No output
from either published spectrum is used to fix the integrand.
-/
namespace AdS4CFT3.MellinKOneEinsteinOddMeasurement
open Real MeasureTheory Set
open MellinOddKKHalfResolvent (unit ray)
open MellinOddKKHalfSpinProjection (shadow polynomial)
open MellinKOneOddMixedSources (coordinate)
open MellinKOneEulerResolvent (euler)
open MellinKOneOddMixedInversion (block coordinate_jacobian block_transformed)
open MellinKOneOddMixedSpectrum (longNorm)
open MellinKOneEinsteinOddSource (common coeff slice)
noncomputable section

def raw (j:ℕ) (outer:ℝ):ℝ:=∫z,block (j+2) z/z*(outer*slice z) ∂unit
def shift (j:ℕ) (outer:ℝ):ℝ:=(longNorm j:ℝ)/(-1536*π^2)*raw j outer
/-- The rational correction in units π⁻² *before* the literal
notebook's extra overall factor. -/
def delta (j:ℕ):ℚ:=longNorm j*shadow (j+2) coeff/48

theorem raw_odd (j:ℕ) (physical:2≤j) (outer:ℝ):
    raw j outer= -32*outer*(shadow (j+2) coeff:ℝ):=by
  have E:raw j outer=(outer*(-48/π))*
      (∫x,euler (j+2) x*(sqrt x*polynomial coeff x) ∂ray):=by
    unfold raw
    rw [coordinate_jacobian,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have pos:0<x:=hx
    have z:0<coordinate x:=by unfold coordinate;positivity
    rw [MellinKOneEinsteinOddSource.coordinate_source pos,←block_transformed _ pos]
    field_simp [z.ne',pi_ne_zero] <;> ring
  rw [E,(MellinOddKKHalfSpinProjection.cut coeff (by omega:4≤j+2)
    (MellinKOneEulerOrthogonality.actual_kernel (j+2))).2]
  field_simp [pi_ne_zero] <;> ring

theorem signed_shift (j:ℕ) (physical:2≤j) (outer:ℝ):
    shift j outer=outer*(delta j:ℝ)/π^2:=by
  rw [shift,raw_odd j physical outer]
  unfold delta;push_cast;ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
theorem projections:delta 2= -245529312/1105 ∧ delta 4= -52711984/2261 :=by decide +kernel

/-- Independent old k=2 coefficients and main-text k=1 results. The
π⁻⁴ terms are unchanged, exactly as follows from even/odd splitting. -/
theorem main_text:
    (1645242368/(1125*π^4)-207785984/(663*π^2))+shift 2 1=
      1645242368/(1125*π^4)-1775517856/(3315*π^2) ∧
    (80952501344/(25725*π^4)-2170015744/(6783*π^2))+shift 4 1=
      80952501344/(25725*π^4)-2328151696/(6783*π^2):=by
  rw [signed_shift 2 (by decide),signed_shift 4 (by decide),projections.1,projections.2]
  push_cast
  constructor <;> field_simp [pi_ne_zero] <;> ring

/-- With the literal ancillary number left attached, the two
projections acquire an additional π⁻⁴ and scale, while preserving
their sign and relative ratio. This is an explicit normalization
interface, not a universal correction to the rest of the notebook. -/
theorem as_printed:
    shift 2 common= -670458707968/(3315*π^6) ∧
    shift 4 common= -431816572928/(20349*π^6):=by
  rw [signed_shift 2 (by decide),signed_shift 4 (by decide),projections.1,projections.2]
  unfold common;push_cast
  constructor <;> field_simp [pi_ne_zero] <;> ring

theorem unequal {j:ℕ} (physical:2≤j) (nonzero:delta j≠0):shift j common≠shift j 1:=by
  rw [signed_shift j physical,signed_shift j physical]
  intro E
  have nz:(delta j:ℝ)≠0:=by exact_mod_cast nonzero
  have E':common*(delta j:ℝ)=1*(delta j:ℝ):=(div_left_inj₀ (pow_ne_zero 2 pi_ne_zero)).mp E
  exact (ne_of_gt MellinKOneEinsteinOddSource.common_large) (mul_right_cancel₀ nz E')
#print axioms main_text
#print axioms as_printed
end
end AdS4CFT3.MellinKOneEinsteinOddMeasurement
