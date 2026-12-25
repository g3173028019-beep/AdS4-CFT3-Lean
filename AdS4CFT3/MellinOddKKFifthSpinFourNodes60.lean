import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 4 subtraction on external charges 62–67

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinFourNodes60
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p60:meshPoint table 3 2 60:=by decide +kernel
private theorem p61:meshPoint table 3 2 61:=by decide +kernel
private theorem p62:meshPoint table 3 2 62:=by decide +kernel
private theorem p63:meshPoint table 3 2 63:=by decide +kernel
private theorem p64:meshPoint table 3 2 64:=by decide +kernel
private theorem p65:meshPoint table 3 2 65:=by decide +kernel

theorem verified:interval table 3 2 60 6:=(concatenate (single p60) (concatenate (single p61) (concatenate (single p62) (concatenate (single p63) (concatenate (single p64) (single p65))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinFourNodes60
