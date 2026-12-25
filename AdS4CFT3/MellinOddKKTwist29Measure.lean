import AdS4CFT3.MellinOddKKTwist29SourceGrid
import AdS4CFT3.MellinOddKKFiniteTwistCutFrameCore
/-!
# Independent absolute τ=29 charge-measure and original ACR scalar cut

The exact absolute Einstein, independent R⁴ and free norm factors
are all those of the original frame. Each tree strength is
separately compared before the alternating published quartic is
inverted. These are arithmetic checks until the actual source
triangle proofs are assembled.
-/
namespace AdS4CFT3.MellinOddKKTwist29Measure
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)

def readout (b q l:ℕ):ℚ:=
    if b=0 then MellinOddKKTwist29SourceGrid.next3 q l
    else if b=1 then MellinOddKKTwist29SourceGrid.next5 q l
    else if b=2 then MellinOddKKTwist29SourceGrid.next7 q l
    else if b=3 then MellinOddKKTwist29SourceGrid.next9 q l
    else if b=4 then MellinOddKKTwist29SourceGrid.next11 q l
    else if b=5 then MellinOddKKTwist29SourceGrid.next13 q l
    else if b=6 then MellinOddKKTwist29SourceGrid.next15 q l
    else MellinOddKKSixthTriangle.table (oddCharge b) q l

def scalar (b q:ℕ):ℚ:=readout b q 0

def mass:ℕ→ℚ
  | 0=>16111992350651433736854471975761990625/170285414762418274304
  | 1=>306565831615592139251812487335533909375/271536201918450761728
  | 2=>201105867485158078326579462869311584375/33942025239806345216
  | 3=>2578815646982731683818413310672859375/124959135719489536
  | 4=>8609772613166306565116934060394509375/154019399840301056
  | 5=>9814824282676359736490680496413771875/77009699920150528
  | 6=>13099818719938208545011528794615625/51203257925632
  | 7=>761539490113285333235873884487315625/1638504253620224
  | 8=>2547169521648123842975914308196171875/3277008507240448
  | 9=>74714573471154876858479837411503125/61830349193216
  | 10=>13537619923432207971492011403140625/7728793649152
  | 11=>145474281360596491812110966504765625/61830349193216
  | 12=>2988443726772202510276340484984375/1047972020224
  | 13=>12015953120566983128439623484375/4294967296
  | _=>0

def loopValue:ℚ:=7410111787410938194732932096000000/584803025179

def share (b:ℕ):ℚ:=mass b/loopValue

theorem entries:∀b:Fin 14,tree scalar 13 b.val=mass b.val:=by
  decide +kernel

theorem loop_exact:loop 13=loopValue:=by
  decide +kernel

theorem total:∑b∈range 14,mass b=loopValue:=by
  decide +kernel

theorem positive:∀b:Fin 14,0<mass b.val:=by
  decide +kernel

theorem mass_total (f:ℚ→ℚ):
    (∑b∈range 14,mass b*f (charge 13 b))=
      loopValue*∑b∈range 14,share b*f (charge 13 b):=by
  have H:loopValue≠0:=by decide +kernel
  rw [mul_sum];apply sum_congr rfl;intro b hb
  unfold share;field_simp [H]

#print axioms entries
#print axioms loop_exact
#print axioms total
end AdS4CFT3.MellinOddKKTwist29Measure
