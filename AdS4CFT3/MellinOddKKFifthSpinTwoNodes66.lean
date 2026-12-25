import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 2 subtraction on external charges 68–70

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinTwoNodes66
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p66:meshPoint table 4 1 66:=by decide +kernel
private theorem p67:meshPoint table 4 1 67:=by decide +kernel
private theorem p68:meshPoint table 4 1 68:=by decide +kernel

theorem verified:interval table 4 1 66 3:=(concatenate (single p66) (concatenate (single p67) (single p68)))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinTwoNodes66
