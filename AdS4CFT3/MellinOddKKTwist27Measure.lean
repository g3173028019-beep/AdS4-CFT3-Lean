import AdS4CFT3.MellinOddKKTwist27SourceGrid
import AdS4CFT3.MellinOddKKFiniteTwistCutFrameCore
/-!
# Independent absolute τ=27 charge-measure and original ACR scalar cut

The exact absolute Einstein, independent R⁴ and free norm factors
are all those of the original frame. Each tree strength is
separately compared before the alternating published quartic is
inverted. These are arithmetic checks until the actual source
triangle proofs are assembled.
-/
namespace AdS4CFT3.MellinOddKKTwist27Measure
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)

def readout (b q l:ℕ):ℚ:=
    if b=0 then MellinOddKKTwist27SourceGrid.next3 q l
    else if b=1 then MellinOddKKTwist27SourceGrid.next5 q l
    else if b=2 then MellinOddKKTwist27SourceGrid.next7 q l
    else if b=3 then MellinOddKKTwist27SourceGrid.next9 q l
    else if b=4 then MellinOddKKTwist27SourceGrid.next11 q l
    else if b=5 then MellinOddKKTwist27SourceGrid.next13 q l
    else MellinOddKKSixthTriangle.table (oddCharge b) q l

def scalar (b q:ℕ):ℚ:=readout b q 0

def mass:ℕ→ℚ
  | 0=>17363208277353816129702156387756075/348945522054135808
  | 1=>486390223188911169290357169299325/822984721825792
  | 2=>3638971594321983157145344260498675/1178870006939648
  | 3=>12608653248869079350011501500937875/1178870006939648
  | 4=>140938081313426859417532339437675/4894115233792
  | 5=>10897098238505689824170892760425/167168180224
  | 6=>204536069798253443742646729575/1577058304
  | 7=>828428274337384810585479008025/3556769792
  | 8=>43644810438358287946390641913875/113816633344
  | 9=>8289889975065860917872187596525/14227079168
  | 10=>218556980609299961330612035125/268435456
  | 11=>273922869967570671348360234375/268435456
  | 12=>2212751422538035589673966628125/2147483648
  | _=>0

def loopValue:ℚ:=699064765294544865511206912000/162490421

def share (b:ℕ):ℚ:=mass b/loopValue

theorem entries:∀b:Fin 13,tree scalar 12 b.val=mass b.val:=by
  decide +kernel

theorem loop_exact:loop 12=loopValue:=by
  decide +kernel

theorem total:∑b∈range 13,mass b=loopValue:=by
  decide +kernel

theorem positive:∀b:Fin 13,0<mass b.val:=by
  decide +kernel

theorem mass_total (f:ℚ→ℚ):
    (∑b∈range 13,mass b*f (charge 12 b))=
      loopValue*∑b∈range 13,share b*f (charge 12 b):=by
  have H:loopValue≠0:=by decide +kernel
  rw [mul_sum];apply sum_congr rfl;intro b hb
  unfold share;field_simp [H]

#print axioms entries
#print axioms loop_exact
#print axioms total
end AdS4CFT3.MellinOddKKTwist27Measure
