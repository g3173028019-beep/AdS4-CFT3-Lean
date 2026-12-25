import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 4 subtraction on external charges 68–71

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinFourNodes66
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p66:meshPoint table 3 2 66:=by decide +kernel
private theorem p67:meshPoint table 3 2 67:=by decide +kernel
private theorem p68:meshPoint table 3 2 68:=by decide +kernel
private theorem p69:meshPoint table 3 2 69:=by decide +kernel

theorem verified:interval table 3 2 66 4:=(concatenate (single p66) (concatenate (single p67) (concatenate (single p68) (single p69))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinFourNodes66
