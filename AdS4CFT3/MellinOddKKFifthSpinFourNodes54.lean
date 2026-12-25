import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 4 subtraction on external charges 56–61

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinFourNodes54
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p54:meshPoint table 3 2 54:=by decide +kernel
private theorem p55:meshPoint table 3 2 55:=by decide +kernel
private theorem p56:meshPoint table 3 2 56:=by decide +kernel
private theorem p57:meshPoint table 3 2 57:=by decide +kernel
private theorem p58:meshPoint table 3 2 58:=by decide +kernel
private theorem p59:meshPoint table 3 2 59:=by decide +kernel

theorem verified:interval table 3 2 54 6:=(concatenate (single p54) (concatenate (single p55) (concatenate (single p56) (concatenate (single p57) (concatenate (single p58) (single p59))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinFourNodes54
