import AdS4CFT3.MellinOddKKFiniteTwistTreeLoop
import AdS4CFT3.MellinOddKKSixthConsecutivePhysicalWindow
/-!
# First unclosed odd mixed shell: the two missing tree primaries at twist nineteen

Seven of the nine physical internal-charge channels are now fixed by
the true finite Ward source, including the sixth scalar at p=7.
The independent one-loop pole inversion at τ=19 imposes a single
rational relation on the two missing, separately measurable Einstein
primaries. It never determines both. A future direct measurement of
either gives a cross-side prediction for the other.
-/
namespace AdS4CFT3.MellinOddKKNextTwistBalance
open Finset
open MellinOddKKFiniteTwistCutFrame (gravity contact free tree loop)
open MellinOddKKFiniteTwistTreeLoop (known primary observe Inputs)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthTriangle (table)
open MellinOddKKSixthFiniteSource (Archive)

def factor (b:ℕ):ℚ:=gravity b*contact 8 b/free 8 b
def measuredTail:ℚ:=∑i∈range 7,tree known 8 (2+i)
theorem tail_rows (H:Inputs 8) {i:ℕ} (hi:i<7):primary (2+i) (8-(2+i))=known (2+i) (8-(2+i)):=by
  have d:8-(2+i)≤6:=by omega
  unfold primary known;rw [if_neg (by omega)]
  by_cases zero:i=0
  · subst i
    have p:oddCharge (2+0)=7:=by norm_num [oddCharge]
    have old:=H 2 (by decide)
    have hp:oddCharge 2=7:=by norm_num [oddCharge]
    rw [hp] at old
    rw [p];change MellinOddKKChargeReadout.spectrum 7 6 0=table 7 6 0
    have E:=MellinOddKKSixthConsecutivePhysicalWindow.complete (⟨1,by decide⟩:Fin 4) old 6 0 (by decide)
    simpa [MellinOddKKSixthConsecutivePhysicalWindow.height] using E
  · have low:8-(2+i)≤5:=by omega
    rw [MellinOddKKSixthTriangle.lower _ _ _ (by omega)]
    exact (H (2+i) (by omega)).lower _ _ (by omega)

theorem checked_constants:
    factor 0≠0 ∧ factor 1=(350/221)*factor 0 ∧
    loop 8=measuredTail+(75225888679690/129298902447)*factor 0 ∧
    measuredTail/loop 8=6291050171941503/6298572760809472:=by decide +kernel

theorem measured (H:Inputs 8):
    observe 8 (fun _=>1)=factor 0*primary 0 8+factor 1*primary 1 7+measuredTail:=by
  unfold observe;simp only [mul_one]
  rw [show 8+1=2+7 by decide,sum_range_add]
  have T:(∑i∈range 7,tree primary 8 (2+i))=measuredTail:=by
    unfold measuredTail;apply sum_congr rfl;intro i hi;unfold tree
    rw [tail_rows H (mem_range.mp hi)]
  rw [T];congr 1
  simp only [sum_range_succ,sum_range_zero,zero_add,tree,factor,Nat.reduceSub];ring

theorem difference (H:Inputs 8):
    observe 8 (fun _=>1)-loop 8=factor 0*(primary 0 8+350/221*primary 1 7-75225888679690/129298902447):=by
  rw [measured H,checked_constants.2.1,checked_constants.2.2.1];ring
theorem test (H:Inputs 8):
    observe 8 (fun _=>1)=loop 8 ↔ primary 0 8+350/221*primary 1 7=75225888679690/129298902447:=by
  rw [←sub_eq_zero, difference H, mul_eq_zero]
  simp only [checked_constants.1,false_or,sub_eq_zero]
#print axioms test
end AdS4CFT3.MellinOddKKNextTwistBalance
