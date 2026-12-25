import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 4 subtraction on external charges 8–13

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinFourNodes6
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p6:meshPoint table 3 2 6:=by decide +kernel
private theorem p7:meshPoint table 3 2 7:=by decide +kernel
private theorem p8:meshPoint table 3 2 8:=by decide +kernel
private theorem p9:meshPoint table 3 2 9:=by decide +kernel
private theorem p10:meshPoint table 3 2 10:=by decide +kernel
private theorem p11:meshPoint table 3 2 11:=by decide +kernel

theorem verified:interval table 3 2 6 6:=(concatenate (single p6) (concatenate (single p7) (concatenate (single p8) (concatenate (single p9) (concatenate (single p10) (single p11))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinFourNodes6
