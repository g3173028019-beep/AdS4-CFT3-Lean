import AdS4CFT3.MellinOddKKTwentyOneAssembledSources
import AdS4CFT3.MellinOddKKTenTraceP7R3
import AdS4CFT3.MellinOddKKTenTraceP7R4
import AdS4CFT3.MellinOddKKTenTraceP7R5
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthThree
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthThree
import AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSix
import AdS4CFT3.MellinOddKKTwentyOneP3Level1
import AdS4CFT3.MellinOddKKTwentyOneP3Level2
import AdS4CFT3.MellinOddKKTwentyOneP3Primary
import AdS4CFT3.MellinOddKKTwentyOneP5Level1
import AdS4CFT3.MellinOddKKTwentyOneP5Level2
import AdS4CFT3.MellinOddKKTwentyOneP5Primary
import AdS4CFT3.MellinOddKKTwentyOneP7Q0
/-!
# Named-export instantiation of the older receipts

Archived CP50/CP51 theorems are the actual fifteen arguments here.
No proof term is substituted by an external claim. This import-heavy
endpoint is preserved for later full assembly, not included in the
reset session's light proof queue.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneArchivedInstantiation
open MellinOddKKTwentyOneAssembledSources (Earlier)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTwentyOneSourceGrid (atSeven)
open MellinOddKKNineteenIntegerChargeGrid (at3 at5)

def earlier (seven:∀q l,q+l<7→spectrum 7 q l=atSeven q l)
    (five:∀q l,q+l<8→spectrum 5 q l=at5 q l)
    (three:∀q l,q+l<9→spectrum 3 q l=at3 q l):Earlier where
  below7:=seven
  below5:=five
  below3:=three
  p7q0:=MellinOddKKTwentyOneP7Q0.radial0
  p7q1:=MellinOddKKTwentyOneP7Q0.radial1
  p7q2:=MellinOddKKTwentyOneP7Q0.radial2
  p7q3:=MellinOddKKTenTraceP7R3.measured
  p7q4:=MellinOddKKTenTraceP7R4.measured
  p7q5:=MellinOddKKTenTraceP7R5.measured
  p7q6:=MellinOddKKTwentyOneCharge7DepthSix.original
  p5q0:=MellinOddKKTwentyOneP5Primary.measured
  p5q1:=MellinOddKKTwentyOneP5Level1.measured
  p5q2:=MellinOddKKTwentyOneP5Level2.measured
  p5q3:=MellinOddKKTwentyOneCharge5DepthThree.original
  p3q0:=MellinOddKKTwentyOneP3Primary.measured
  p3q1:=MellinOddKKTwentyOneP3Level1.measured
  p3q2:=MellinOddKKTwentyOneP3Level2.measured
  p3q3:=MellinOddKKTwentyOneCharge3DepthThree.original

#print axioms earlier
end AdS4CFT3.MellinOddKKTwentyOneArchivedInstantiation
