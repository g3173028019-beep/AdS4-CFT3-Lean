import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 4 subtraction on external charges 14–19

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinFourNodes12
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p12:meshPoint table 3 2 12:=by decide +kernel
private theorem p13:meshPoint table 3 2 13:=by decide +kernel
private theorem p14:meshPoint table 3 2 14:=by decide +kernel
private theorem p15:meshPoint table 3 2 15:=by decide +kernel
private theorem p16:meshPoint table 3 2 16:=by decide +kernel
private theorem p17:meshPoint table 3 2 17:=by decide +kernel

theorem verified:interval table 3 2 12 6:=(concatenate (single p12) (concatenate (single p13) (concatenate (single p14) (concatenate (single p15) (concatenate (single p16) (single p17))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinFourNodes12
