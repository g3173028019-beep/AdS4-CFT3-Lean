import AdS4CFT3.MellinOddKKIntegerReplay
/-!
# Four exact highest-diagonal interpolation certificates

Each of the spin-six, spin-four/radial-one, spin-two/radial-two and
scalar/radial-three equations is checked at its separately proved
root count, using the common-denominator integer angular replay.
The compiled VM is not the proof and no native-decision axiom is used.
-/
namespace AdS4CFT3.MellinOddKKThirdUpperReplay
open MellinOddKKIntegerReplay (Checked)
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

theorem spinSix:Checked 0 3 30:=by decide +kernel
theorem spinFour:Checked 1 2 41:=by decide +kernel
theorem spinTwo:Checked 2 1 43:=by decide +kernel
theorem scalar:Checked 3 0 42:=by decide +kernel
#print axioms scalar
end AdS4CFT3.MellinOddKKThirdUpperReplay
