import AdS4CFT3.MellinKOneOddMixedSources
import Mathlib.Data.Nat.Factorial.DoubleFactorial
/-!
# k=1 protected and anomalous R|R⁴ OPE data from odd crossed cuts

The three signed terms come from three independent source polynomials.
The odd-spin semishort is not a direct [0120] readout: its two
neighbouring [0040] protected multiplets must first be subtracted.
No value printed in the ACR main text is used as their definition.
The rational unit is c₁=2^(1/3)/(3^(2/3)π^(8/3)); the c_T order is −8/3.
-/
namespace AdS4CFT3.MellinKOneOddMixedSpectrum
open Finset Real
open MellinKOneOddMixedSources (Channel degree monoms scale)
open MellinOddKKHalfSpinProjection (shadow)
def hf (j:ℕ) : ℚ := (Nat.doubleFactorial (2*j-1):ℚ)/2^j
def pref (n:ℕ) : ℚ := 196608*(2*(n:ℚ)+1)*n.factorial*(2*n+1).factorial/
  (4^(n+2)*hf n*hf (n+1)^2)
def free2 (j:ℕ) : ℚ := (2*(j:ℚ)+1)*j.factorial*(j+4).factorial/
  (8*hf (j+4)*hf (j+1))
def longNorm (j:ℕ) : ℚ :=
  let n:=j+2
  let x:ℚ:=j
  (-4*1536*512)*(x+1)*(x+2)*(2*x+3)*j.factorial^4/
    (free2 j*hf j^2*hf n^2)*(hf j/(4^(j+6)*j.factorial))*
    ((2*n+1).factorial/(n.factorial:ℚ)^2)

def plusOdd (j:ℕ) : ℚ := 6*pref (j+2)*shadow (j+2) (monoms .plus)
def mid (j:ℕ) : ℚ := let x:ℚ:=j;6*(x+2)^2/((2*x+3)*(2*x+5))
def left (j:ℕ) : ℚ := let x:ℚ:=j;12*(x+2)^4/((2*x+3)^2*(2*x+5)^2)
/-- The original [0120] discontinuity has a minus sign; the
semishort inversion equation has the other. -/
def semishortRhs (j:ℕ) : ℚ := 3*pref (j+2)*shadow (j+2) (monoms .semishort)
def semishortOdd (j:ℕ) : ℚ :=
  (semishortRhs j-left j*plusOdd (j-1)-(3/4)*plusOdd (j+1))/mid j
def gammaOdd (j:ℕ) : ℚ := 6*longNorm j*shadow (j+2) (monoms .anomalous)

theorem unique_semishort (j:ℕ) (v:ℚ) :
    left j*plusOdd (j-1)+mid j*v+(3/4)*plusOdd (j+1)=semishortRhs j ↔
    v=semishortOdd j := by
  have nz:mid j≠0:=by unfold mid;positivity
  rw [semishortOdd,eq_div_iff nz]
  constructor <;> intro e <;> linarith

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
/-- Direct odd-twist outputs from the source moments, including the
unprotected minus sign. These are not the whole unorbifolded answers
because the common even-twist cut must be restored. -/
theorem odd_measurements :
    plusOdd 4=9367839068651520/6298655363 ∧
    semishortOdd 5=1688849860263936/72177105 ∧
    gammaOdd 6= -663932318515200/2956811 := by decide +kernel

noncomputable section
def unitOne : ℝ := (2:ℝ)^(1/3:ℝ)/((3:ℝ)^(2/3:ℝ)*π^(8/3:ℝ))
def assembled (evenPole evenRegular oddPart : ℚ) : ℝ :=
  unitOne*(2*(evenPole:ℝ)/π^2+2*(evenRegular:ℝ)+(oddPart:ℝ))

/-- Spherical (k=1) and orbifolded (k=2) calculations have the same
even-twist shape but not this common vertex unit. The conversion uses
k^(−2/3) in the paper's R⁴ normalization, not a fit to the table. -/
theorem vertex_units : (2:ℝ)^(2/3:ℝ) *
    ((2/3:ℝ)^(2/3:ℝ)/π^(8/3:ℝ))=2*unitOne := by
  rw [Real.div_rpow (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤3)]
  unfold unitOne
  have two: (2:ℝ)^(2/3:ℝ)*(2:ℝ)^(2/3:ℝ)=2*(2:ℝ)^(1/3:ℝ):=by
    rw [←Real.rpow_add (by norm_num),show (2/3:ℝ)+2/3=1+1/3 by norm_num,
      Real.rpow_add (by norm_num),Real.rpow_one]
  field_simp (disch:=positivity) <;> linear_combination two

/-- Attach the older even-twist inversion by its exact two rational
components. The result is the signed main-text coefficient, not just
its magnitude or its normalized distribution. -/
theorem reported :
    assembled (22291954008064/4357815) (1561306511441920/6298655363) (plusOdd 4)=
      unitOne*((44583908016128/4357815)/π^2+12490452091535360/6298655363) ∧
    assembled (254814018760343552/3277699425) (281474976710656/72177105) (semishortOdd 5)=
      unitOne*((509628037520687104/3277699425)/π^2+2251799813685248/72177105) ∧
    assembled (-512640462848/693) (-110655386419200/2956811) (gammaOdd 6)=
      unitOne*((-1025280925696/693)/π^2-885243091353600/2956811) := by
  rw [odd_measurements.1,odd_measurements.2.1,odd_measurements.2.2]
  unfold assembled
  refine ⟨?_,?_,?_⟩ <;> apply congrArg (fun x:ℝ=>unitOne*x) <;> push_cast <;> ring

/-- In particular, the sign of each of these three odd-only
contributions survives restoring the positive coupling conversion. -/
theorem signed : 0<unitOne*(plusOdd 4:ℝ) ∧ 0<unitOne*(semishortOdd 5:ℝ) ∧
    unitOne*(gammaOdd 6:ℝ)<0 := by
  rw [odd_measurements.1,odd_measurements.2.1,odd_measurements.2.2]
  have pos:0<unitOne:=by unfold unitOne;positivity
  norm_num [pos]
#print axioms reported
end
end AdS4CFT3.MellinKOneOddMixedSpectrum
