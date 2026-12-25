import AdS4CFT3.MellinKOneLowSpinComparison
import AdS4CFT3.MellinKOneMixedMassNormalization
/-!
# Predicting the exceptional k=1 scalar finite part from localization

The mixed RR⁴ susceptibility and long-spin-0 datum are independently
specified by the two sphere localization and correlator expressions.
Only the scalar-sensitive M⁴ projection is selected; no unmeasured
finite nonlocal amplitude is assumed to vanish in the unprojected theory.
-/
namespace AdS4CFT3.MellinKOneLocalizedMixedLowSpin
open Real
open MellinKOneOddMixedSpectrum (unitOne)
open MellinKOneMixedMassNormalization (sphere1 sphere2 orbifold difference)
open MellinKOneLowSpinComparison (Entry spherical continued physical_minus_continued)
noncomputable section

/-- The M⁴ direction has sphere susceptibility π⁴/1792 per physical
contact coefficient. The coefficient below is inferred from the sphere
only, not defined by subtracting the scalar anomalous dimensions. -/
def fromSphere : ℝ := 1792*(sphere1-orbifold*sphere2)/π^4

theorem sphere_component : fromSphere = 5600*unitOne := by
  unfold fromSphere
  rw [difference]
  field_simp (disch:=positivity)
  <;> ring

def spherePrediction (e:Entry):ℝ :=
  continued e + if e=.long0 then -192*fromSphere else 0

theorem seven_from_sphere (e:Entry): spherePrediction e = spherical e := by
  have m:=physical_minus_continued e
  unfold spherePrediction
  rw [sphere_component]
  by_cases he:e=.long0
  · rw [if_pos he] at m ⊢
    linarith
  · rw [if_neg he] at m ⊢
    linarith

/-- Scheme-independent equality of the two observed residuals. Its
body contains neither an inferred Wilson coefficient nor a choice of
how to split a finite contact and an unmeasured nonlocal piece. -/
theorem two_observable_relation :
    (spherical .long0-continued .long0)*π^4 +
      344064*(sphere1-orbifold*sphere2)=0 := by
  rw [physical_minus_continued,difference]
  simp only [if_true]
  ring

theorem zero_scalar_shift_excluded :
    spherical .long0 ≠ continued .long0 := by
  have p:0<unitOne:=by unfold unitOne;positivity
  have e:=physical_minus_continued Entry.long0
  simp only [if_true] at e
  intro h;rw [h,sub_self] at e;linarith

#print axioms seven_from_sphere
#print axioms two_observable_relation
end
end AdS4CFT3.MellinKOneLocalizedMixedLowSpin
