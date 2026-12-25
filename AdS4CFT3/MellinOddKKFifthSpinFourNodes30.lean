import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 4 subtraction on external charges 32–37

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinFourNodes30
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p30:meshPoint table 3 2 30:=by decide +kernel
private theorem p31:meshPoint table 3 2 31:=by decide +kernel
private theorem p32:meshPoint table 3 2 32:=by decide +kernel
private theorem p33:meshPoint table 3 2 33:=by decide +kernel
private theorem p34:meshPoint table 3 2 34:=by decide +kernel
private theorem p35:meshPoint table 3 2 35:=by decide +kernel

theorem verified:interval table 3 2 30 6:=(concatenate (single p30) (concatenate (single p31) (concatenate (single p32) (concatenate (single p33) (concatenate (single p34) (single p35))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinFourNodes30
