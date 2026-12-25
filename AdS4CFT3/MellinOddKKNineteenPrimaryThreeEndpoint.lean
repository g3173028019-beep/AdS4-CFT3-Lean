import AdS4CFT3.MellinOddKKWardNineteenP3Q0
import AdS4CFT3.MellinOddKKWardNineteenP3Q2
import AdS4CFT3.MellinOddKKWardNineteenP3Q4
import AdS4CFT3.MellinOddKKWardNineteenP3Q6
import AdS4CFT3.MellinOddKKWardNineteenP3Q8
import AdS4CFT3.MellinOddKKPhysicalBoundaryStep
/-!
# True source-local scalar endpoint at KK charge 3

All 9 incoming Ward residues on this distinct physical diagonal are
certified before evaluation of the mixed one-loop sum. Older primary
levels are the only input boundary.
-/
namespace AdS4CFT3.MellinOddKKNineteenPrimaryThreeEndpoint
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKPhysicalBoundaryStep (extend)
open MellinOddKKNineteenIntegerChargeGrid (at3 at5)
theorem source3 (q:Fin 9):trial at3 3 q.val (8-q.val)=at3 q.val (8-q.val):=by
  fin_cases q
  · exact MellinOddKKWardNineteenP3Q0.radial0
  · exact MellinOddKKWardNineteenP3Q0.radial1
  · exact MellinOddKKWardNineteenP3Q2.radial2
  · exact MellinOddKKWardNineteenP3Q2.radial3
  · exact MellinOddKKWardNineteenP3Q4.radial4
  · exact MellinOddKKWardNineteenP3Q4.radial5
  · exact MellinOddKKWardNineteenP3Q6.radial6
  · exact MellinOddKKWardNineteenP3Q6.radial7
  · exact MellinOddKKWardNineteenP3Q8.radial8

theorem shell3 (prior:∀i j,i+j≤7→spectrum 3 i j=at3 i j):
    ∀i j,i+j≤8→spectrum 3 i j=at3 i j:=extend 3 7 at3 prior source3

theorem physical_scalar (old:∀i j,i+j≤7→spectrum 3 i j=at3 i j):
    spectrum 3 8 0=5990745027050/129298902447:=
  (shell3 old 8 0 (by decide)).trans (by decide +kernel)
#print axioms physical_scalar

end AdS4CFT3.MellinOddKKNineteenPrimaryThreeEndpoint
