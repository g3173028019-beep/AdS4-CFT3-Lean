import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 2 subtraction on external charges 50–55

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinTwoNodes48
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p48:meshPoint table 4 1 48:=by decide +kernel
private theorem p49:meshPoint table 4 1 49:=by decide +kernel
private theorem p50:meshPoint table 4 1 50:=by decide +kernel
private theorem p51:meshPoint table 4 1 51:=by decide +kernel
private theorem p52:meshPoint table 4 1 52:=by decide +kernel
private theorem p53:meshPoint table 4 1 53:=by decide +kernel

theorem verified:interval table 4 1 48 6:=(concatenate (single p48) (concatenate (single p49) (concatenate (single p50) (concatenate (single p51) (concatenate (single p52) (single p53))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinTwoNodes48
