import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 4 subtraction on external charges 38–43

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinFourNodes36
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p36:meshPoint table 3 2 36:=by decide +kernel
private theorem p37:meshPoint table 3 2 37:=by decide +kernel
private theorem p38:meshPoint table 3 2 38:=by decide +kernel
private theorem p39:meshPoint table 3 2 39:=by decide +kernel
private theorem p40:meshPoint table 3 2 40:=by decide +kernel
private theorem p41:meshPoint table 3 2 41:=by decide +kernel

theorem verified:interval table 3 2 36 6:=(concatenate (single p36) (concatenate (single p37) (concatenate (single p38) (concatenate (single p39) (concatenate (single p40) (single p41))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinFourNodes36
