import AdS4CFT3.MellinOddKKTwentyOneTenMassTable
import AdS4CFT3.MellinOddKKNineteenWardObservables
import AdS4CFT3.MellinOddKKTwentyOneP7Q0
import AdS4CFT3.MellinOddKKTenTraceP7R3
import AdS4CFT3.MellinOddKKTenTraceP7R4
import AdS4CFT3.MellinOddKKTenTraceP7R5
import AdS4CFT3.MellinOddKKTwentyOneP3Primary
import AdS4CFT3.MellinOddKKTwentyOneP3Level1
import AdS4CFT3.MellinOddKKTwentyOneP3Level2
import AdS4CFT3.MellinOddKKTwentyOneP5Primary
import AdS4CFT3.MellinOddKKTwentyOneP5Level1
import AdS4CFT3.MellinOddKKTwentyOneP5Level2
import AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSix
import AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSeven
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthThree
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFour
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFive
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSix
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSeven
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEight
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthThree
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFour
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFive
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSix
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSeven
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEight
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthNine

/-!
# Original tree ancestry and the complete finite τ=21 odd mixed cut

The new p=3,5,7 source receipts certify the only three diagonals not
already covered. Each of the ten allowed odd KK charges now has
its own tree factor. The independent quartic Mellin pole is summed
only after the physical source triangles have been identified.
-/
namespace AdS4CFT3.MellinOddKKTwentyOnePhysicalShells
open Finset
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKFiniteTwistCutFrame (tree loop gravity contact free charge)
open MellinOddKKWardNineteenTables (recover)
open MellinOddKKNineteenWardObservables (Earlier)

theorem seven_base : ∀i j:Fin 7,i.val+j.val≤6 →
    MellinOddKKSixthTriangle.table 7 i.val j.val=atSeven i.val j.val := by decide +kernel

theorem source7 (q:Fin 8) :
    trial grid7 7 q.val (7-q.val)=row7 q.val := by
  fin_cases q
  · exact MellinOddKKTwentyOneP7Q0.radial0
  · exact MellinOddKKTwentyOneP7Q0.radial1
  · exact MellinOddKKTwentyOneP7Q0.radial2
  · exact MellinOddKKTenTraceP7R3.measured
  · exact MellinOddKKTenTraceP7R4.measured
  · exact MellinOddKKTenTraceP7R5.measured
  · exact MellinOddKKTwentyOneCharge7DepthSix.original
  · exact MellinOddKKTwentyOneCharge7DepthSeven.original

theorem shell7 (earlier : ∀i j,i+j≤6→spectrum 7 i j=atSeven i j)
    (q l:ℕ) (bound:q+l≤7) : spectrum 7 q l=grid7 q l :=
  recover (d:=6) earlier source7 q l bound

theorem source5 (q:Fin 9) :
    trial grid5 5 q.val (8-q.val)=row5 q.val := by
  fin_cases q
  · exact MellinOddKKTwentyOneP5Primary.measured
  · exact MellinOddKKTwentyOneP5Level1.measured
  · exact MellinOddKKTwentyOneP5Level2.measured
  · exact MellinOddKKTwentyOneCharge5DepthThree.original
  · exact MellinOddKKTwentyOneCharge5DepthFour.original
  · exact MellinOddKKTwentyOneCharge5DepthFive.original
  · exact MellinOddKKTwentyOneCharge5DepthSix.original
  · exact MellinOddKKTwentyOneCharge5DepthSeven.original
  · exact MellinOddKKTwentyOneCharge5DepthEight.original

theorem shell5 (earlier : ∀i j,i+j≤7→spectrum 5 i j=MellinOddKKNineteenIntegerChargeGrid.at5 i j)
    (q l:ℕ) (bound:q+l≤8) : spectrum 5 q l=grid5 q l :=
  recover (d:=7) earlier source5 q l bound

theorem source3 (q:Fin 10) :
    trial grid3 3 q.val (9-q.val)=row3 q.val := by
  fin_cases q
  · exact MellinOddKKTwentyOneP3Primary.measured
  · exact MellinOddKKTwentyOneP3Level1.measured
  · exact MellinOddKKTwentyOneP3Level2.measured
  · exact MellinOddKKTwentyOneCharge3DepthThree.original
  · exact MellinOddKKTwentyOneCharge3DepthFour.original
  · exact MellinOddKKTwentyOneCharge3DepthFive.original
  · exact MellinOddKKTwentyOneCharge3DepthSix.original
  · exact MellinOddKKTwentyOneCharge3DepthSeven.original
  · exact MellinOddKKTwentyOneCharge3DepthEight.original
  · exact MellinOddKKTwentyOneCharge3DepthNine.original

theorem shell3 (earlier : ∀i j,i+j≤8→spectrum 3 i j=MellinOddKKNineteenIntegerChargeGrid.at3 i j)
    (q l:ℕ) (bound:q+l≤9) : spectrum 3 q l=grid3 q l :=
  recover (d:=8) earlier source3 q l bound

open MellinOddKKTwentyOneTenMassTable (readout sample mass finite_sum)
def oldGrid (p:ℕ) (q l:ℕ):ℚ:=MellinOddKKSixthTriangle.table p q l
/-- Only the larger fifth-and-later charge bins and the older p=7
triangle are assumed. The p=3 and 5 rows attach to CP49 through the
verified finite-array equivalence. -/
theorem original (earlier:Earlier)
    (others:∀b,2≤b→b≤9→∀i j,i+j≤6→spectrum (oddCharge b) i j=MellinOddKKSixthTriangle.table (oddCharge b) i j)
    {m l b:ℕ} (deg:m+l≤9) (hb:b≤m) : spectrum (oddCharge b) (m-b) l=readout b (m-b) l :=by
  by_cases z:b=0
  · subst b
    rw [readout,if_pos rfl]
    norm_num only [oddCharge,Nat.cast_zero,mul_zero,zero_add,Nat.sub_zero]
    apply shell3 _ m l deg
    intro i j h
    exact (MellinOddKKWardNineteenPhysicalShells.shell3 earlier.atThree i j h).trans
      (MellinOddKKNineteenLiteralBridge.finite3 ⟨i,by omega⟩ ⟨j,by omega⟩ h)
  by_cases o:b=1
  · subst b
    rw [readout,if_neg (by decide),if_pos rfl]
    rw [show oddCharge 1=5 by norm_num [oddCharge]]
    apply shell5 _ _ _ (by omega)
    intro i j h
    exact (MellinOddKKWardNineteenPhysicalShells.shell5 earlier.atFive i j h).trans
      (MellinOddKKNineteenLiteralBridge.finite5 ⟨i,by omega⟩ ⟨j,by omega⟩ h)
  by_cases two:b=2
  · subst b
    rw [readout,if_neg (by decide),if_neg (by decide),if_pos rfl]
    have p:oddCharge 2=7:=by norm_num [oddCharge]
    rw [p]
    apply shell7 _ _ _ (by omega)
    intro i j h
    have A:=others 2 (by decide) (by decide) i j h
    rw [p] at A
    exact A.trans (seven_base ⟨i,by omega⟩ ⟨j,by omega⟩ h)
  rw [readout,if_neg z,if_neg o,if_neg two]
  exact others b (by omega) (by omega) _ _ (by omega)
theorem independent (earlier:Earlier)
    (others:∀b,2≤b→b≤9→∀i j,i+j≤6→spectrum (oddCharge b) i j=MellinOddKKSixthTriangle.table (oddCharge b) i j):
    (∑b∈range 10,tree MellinOddKKNineteenWardObservables.trueScalar 9 b)=loop 9:=by
  rw [←finite_sum]
  apply sum_congr rfl
  intro b hb
  unfold mass tree sample MellinOddKKNineteenWardObservables.trueScalar
  rw [original earlier others (by decide:9+0≤9) (by have:=mem_range.mp hb;omega)]

#print axioms independent
end AdS4CFT3.MellinOddKKTwentyOnePhysicalShells
