import AdS4CFT3.MellinOddKKWardNineteenP5Q0
import AdS4CFT3.MellinOddKKWardNineteenP5Q2
import AdS4CFT3.MellinOddKKWardNineteenP5Q4
import AdS4CFT3.MellinOddKKWardNineteenP5Q6
import AdS4CFT3.MellinOddKKPhysicalBoundaryStep
import AdS4CFT3.MellinOddKKSixthTriangle
/-!
# True source-local scalar endpoint at KK charge 5

All 8 incoming Ward residues on this distinct physical diagonal are
certified before evaluation of the mixed one-loop sum. Older primary
levels are the only input boundary.
-/
namespace AdS4CFT3.MellinOddKKNineteenPrimaryFiveEndpoint
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKPhysicalBoundaryStep (extend)
open MellinOddKKNineteenIntegerChargeGrid (at3 at5)
theorem source5 (q:Fin 8):trial at5 5 q.val (7-q.val)=at5 q.val (7-q.val):=by
  fin_cases q
  · exact MellinOddKKWardNineteenP5Q0.radial0
  · exact MellinOddKKWardNineteenP5Q0.radial1
  · exact MellinOddKKWardNineteenP5Q2.radial2
  · exact MellinOddKKWardNineteenP5Q2.radial3
  · exact MellinOddKKWardNineteenP5Q4.radial4
  · exact MellinOddKKWardNineteenP5Q4.radial5
  · exact MellinOddKKWardNineteenP5Q6.radial6
  · exact MellinOddKKWardNineteenP5Q6.radial7

theorem shell5 (prior:∀i j,i+j≤6→spectrum 5 i j=at5 i j):
    ∀i j,i+j≤7→spectrum 5 i j=at5 i j:=extend 5 6 at5 prior source5

theorem old_array : ∀i j:Fin 7,i.val+j.val≤6→MellinOddKKSixthTriangle.table 5 i.val j.val=at5 i.val j.val :=by decide +kernel

theorem physical_scalar (old:∀i j,i+j≤6→spectrum 5 i j=MellinOddKKSixthTriangle.table 5 i j):
    spectrum 5 7 0=26731715696/79062555:=by
  have B (i j:ℕ) (h:i+j≤6):spectrum 5 i j=at5 i j :=
    (old i j h).trans (old_array ⟨i,by omega⟩ ⟨j,by omega⟩ h)
  exact (shell5 B 7 0 (by decide)).trans (by decide +kernel)
#print axioms physical_scalar

end AdS4CFT3.MellinOddKKNineteenPrimaryFiveEndpoint
