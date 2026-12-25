import AdS4CFT3.MellinKOneInversionRange
import AdS4CFT3.MellinKOneEinsteinOddSource
/-!
# Finite-spin contact boundaries in spherical ABJM

On the physical spin lattices, the first convergent R|R⁴ entries are
(A,+) spin 4, (A,2) spin 5, and the twist-two long spin 6. For pure R|R
anomalous dimensions the threshold is instead spin 2. The assertions
below concern the independently present odd crossed source. They do
not claim that arbitrary correlated counterterm subtractions or other
unknown data are uniquely fixed by extending the transform.
-/
namespace AdS4CFT3.MellinKOnePhysicalSpinRange
open MeasureTheory
open MellinOddKKHalfResolvent (ray)
open MellinKOneOddMixedSources (Channel degree monoms)
open MellinKOneInversionRange (sharp angular)
noncomputable section

theorem source_positive (s:Channel):∀i,0<monoms s i:=by
  cases s <;> decide +kernel

theorem mixed (s:Channel) (j:ℕ):
    Integrable (angular (monoms s) (j+2)) ray ↔ degree s+1≤j+2:=
  sharp _ (fun i=>(source_positive s i).le) (source_positive s _)

theorem plus_even (l:ℕ):Integrable (angular (monoms .plus) (2*l+2)) ray ↔ 2≤l:=by
  rw [mixed]
  change 4+1≤2*l+2 ↔ 2≤l
  omega

theorem semishort_odd (l:ℕ):Integrable (angular (monoms .semishort) ((2*l+1)+2)) ray ↔ 2≤l:=by
  rw [mixed]
  change 5+1≤2*l+1+2 ↔ 2≤l
  omega

theorem long_even (l:ℕ):Integrable (angular (monoms .anomalous) (2*l+2)) ray ↔ 3≤l:=by
  rw [mixed]
  change 6+1≤2*l+2 ↔ 3≤l
  omega

theorem pure_even (l:ℕ):Integrable (angular MellinKOneEinsteinOddSource.coeff (2*l+2)) ray ↔ 1≤l:=by
  have q:∀i,0<MellinKOneEinsteinOddSource.coeff i:=by decide +kernel
  rw [sharp _ (fun i=>(q i).le) (q _)]
  omega

/-- The immediately preceding allowed spins fail integrability; this
is stronger than an implementation not returning those values. -/
theorem first_exclusions:
    ¬Integrable (angular (monoms .plus) 4) ray ∧
    ¬Integrable (angular (monoms .semishort) 5) ray ∧
    ¬Integrable (angular (monoms .anomalous) 6) ray ∧
    ¬Integrable (angular MellinKOneEinsteinOddSource.coeff 2) ray:=by
  exact ⟨fun h=>by have:= (plus_even 1).1 h;omega,
    fun h=>by have:=(semishort_odd 1).1 h;omega,
    fun h=>by have:=(long_even 2).1 h;omega,
    fun h=>by have:=(pure_even 0).1 h;omega⟩
#print axioms first_exclusions
end
end AdS4CFT3.MellinKOnePhysicalSpinRange
