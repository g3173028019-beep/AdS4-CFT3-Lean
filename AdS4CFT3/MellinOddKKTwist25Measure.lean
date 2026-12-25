import AdS4CFT3.MellinOddKKTwist25SourceGrid
import AdS4CFT3.MellinOddKKFiniteTwistCutFrame
/-!
# Independent absolute τ=25 charge-measure and original ACR scalar cut

The exact absolute Einstein, independent R⁴ and free norm factors
are all those of the original frame. Each tree strength is
separately compared before the alternating published quartic is
inverted. These are arithmetic checks until the actual source
triangle proofs are assembled.
-/
namespace AdS4CFT3.MellinOddKKTwist25Measure
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)

def readout (b q l:ℕ):ℚ:=
    if b=0 then MellinOddKKTwist25SourceGrid.next3 q l
    else if b=1 then MellinOddKKTwist25SourceGrid.next5 q l
    else if b=2 then MellinOddKKTwist25SourceGrid.next7 q l
    else if b=3 then MellinOddKKTwist25SourceGrid.next9 q l
    else if b=4 then MellinOddKKTwist25SourceGrid.next11 q l
    else MellinOddKKSixthTriangle.table (oddCharge b) q l

def scalar (b q:ℕ):ℚ:=readout b q 0

def mass:ℕ→ℚ
  | 0=>1090467243915767247751551201178125/43618190256766976
  | 1=>103069259488678972862921058132496875/348945522054135808
  | 2=>2847572272623482450099692429415625/1856093202415616
  | 3=>49820727978523917411428154917390625/9430960055517184
  | 4=>774181060208657400554315119434375/54831163113472
  | 5=>1821413313116307378782774150315625/57505853997056
  | 6=>10412866947924676556806644534375/167168180224
  | 7=>147262943063071736429328825553125/1337345441792
  | 8=>5041691539209322320819323953125/28454158336
  | 9=>29538072335188335400935987909375/113816633344
  | 10=>9627252381202281536677482140625/28454158336
  | 11=>758639240526021585043630078125/2147483648
  | _=>0

def loopValue:ℚ:=219956297478894711154368000000/162490421

def share (b:ℕ):ℚ:=mass b/loopValue

theorem entries:∀b:Fin 12,tree scalar 11 b.val=mass b.val:=by
  decide +kernel

theorem loop_exact:loop 11=loopValue:=by
  decide +kernel

theorem total:∑b∈range 12,mass b=loopValue:=by
  decide +kernel

theorem positive:∀b:Fin 12,0<mass b.val:=by
  decide +kernel

theorem mass_total (f:ℚ→ℚ):
    (∑b∈range 12,mass b*f (charge 11 b))=
      loopValue*∑b∈range 12,share b*f (charge 11 b):=by
  have H:loopValue≠0:=by decide +kernel
  rw [mul_sum];apply sum_congr rfl;intro b hb
  unfold share;field_simp [H]

#print axioms entries
#print axioms loop_exact
#print axioms total
end AdS4CFT3.MellinOddKKTwist25Measure
