import AdS4CFT3.MellinKOneLocalizedMixedLowSpin
/-!
# Third independent finite datum: protected ABJM OPE at order cT^(-8/3)

ACR 2207.11138v3, ancillary BpSGR4k1, B2SGR4k1 and BpSGR4k2,
B2SGR4k2; orbifold values also in 2107.10274v4 (2.32). These short
coefficients come from the one-dimensional sector / a fourth derivative
in a single mass direction. They are not the mixed sphere derivative
in the k=1 mass constraint. Crossing leaves *one* independent BPS
datum, not two. Compare it with the effective M⁴ component inferred
from the mixed susceptibility alone, and the long scalar loop residue.
-/
namespace AdS4CFT3.MellinKOneShortLocalizedCheck
open Real
open MellinKOneOddMixedSpectrum (unitOne vertex_units)
open MellinKOneMixedMassNormalization (unitTwo orbifold sphere1 sphere2 difference)
open MellinKOneLocalizedMixedLowSpin (fromSphere sphere_component)
open MellinKOneLowSpinComparison (spherical continued physical_minus_continued)
noncomputable section

def plusOne:ℝ:=40960*(2:ℝ)^(1/3:ℝ)*(368+45*π^2)/
    (45*(3:ℝ)^(2/3:ℝ)*π^(14/3:ℝ))
def twoOne:ℝ:=40960*(2:ℝ)^(1/3:ℝ)*(368+45*π^2)/
    (9*(3:ℝ)^(2/3:ℝ)*π^(14/3:ℝ))
def plusTwo:ℝ:=1507328*(2/3:ℝ)^(2/3:ℝ)/(9*π^(14/3:ℝ))
def twoTwo:ℝ:=7536640*(2/3:ℝ)^(2/3:ℝ)/(9*π^(14/3:ℝ))

theorem crossing:twoOne=5*plusOne ∧ twoTwo=5*plusTwo:=by
  constructor <;> simp only [twoOne,twoTwo,plusOne,plusTwo] <;> ring

theorem graded:π^(14/3:ℝ)=π^(8/3:ℝ)*π^2:=by
  rw [show (14/3:ℝ)=8/3+2 by norm_num,Real.rpow_add pi_pos]
  norm_num

theorem short_units:
    plusOne=unitOne*((3014656/9)/π^2+40960) ∧
    plusTwo=unitTwo*((1507328/9)/π^2):=by
  constructor
  · unfold plusOne unitOne;rw [graded];field_simp (disch:=positivity) <;> ring
  · unfold plusTwo unitTwo;rw [graded];ring

/-- With no information from the finite scalar or the cut moments,
the protected one-loop OPE change fixes the *same* component selected
by the mixed sphere derivative. The second short value is related by
the independent topological crossing identity. -/
theorem short_difference:
    plusOne-orbifold*plusTwo=40960*unitOne ∧ twoOne-orbifold*twoTwo=204800*unitOne:=by
  have K:orbifold*unitTwo=2*unitOne:=vertex_units
  have E:plusOne-orbifold*plusTwo=40960*unitOne:=by
    rw [short_units.1,short_units.2,←mul_assoc,K]
    ring
  refine ⟨E,?_⟩
  rw [crossing.1,crossing.2]
  linear_combination 5*E

theorem sphere_predicts_short:
    plusOne-orbifold*plusTwo=(256/35)*fromSphere ∧
    twoOne-orbifold*twoTwo=(256/7)*fromSphere:=by
  rw [short_difference.1,short_difference.2,sphere_component]
  constructor <;> ring

/-- A three-readout finite test, with the contact variable eliminated.
The first equality compares different sphere/localization components;
the second compares the unprotected scalar OPE and the short OPE.
The second short coefficient gives no independent fourth equation. -/
theorem eliminated:
    5*(plusOne-orbifold*plusTwo)*π^4=65536*(sphere1-orbifold*sphere2) ∧
    4*(spherical .long0-continued .long0)+105*(plusOne-orbifold*plusTwo)=0:=by
  rw [short_difference.1,difference,physical_minus_continued]
  simp only [if_true]
  constructor <;> ring

/-- Schemes that distribute a finite term differently must keep both
relations. The three projected observables alone still do not fix an
unmeasured nonlocal contact split. -/
theorem remaining (b x y z:ℚ) (s:-192*b+x= -1075200) (m:b/1792+y=25/8)
    (short:256/35*b+z=40960):
    x+344064*y=0 ∧ 4*x+105*z=0 ∧ (b=5600 ↔ x=0 ∧ y=0 ∧ z=0):=by
  refine ⟨by linarith,by linarith,?_⟩
  constructor
  · intro eqn;refine ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨eqn,_,_⟩;linarith
#print axioms sphere_predicts_short
#print axioms eliminated
end
end AdS4CFT3.MellinKOneShortLocalizedCheck
