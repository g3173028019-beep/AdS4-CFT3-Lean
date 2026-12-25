import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 4 subtraction on external charges 20–25

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinFourNodes18
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p18:meshPoint table 3 2 18:=by decide +kernel
private theorem p19:meshPoint table 3 2 19:=by decide +kernel
private theorem p20:meshPoint table 3 2 20:=by decide +kernel
private theorem p21:meshPoint table 3 2 21:=by decide +kernel
private theorem p22:meshPoint table 3 2 22:=by decide +kernel
private theorem p23:meshPoint table 3 2 23:=by decide +kernel

theorem verified:interval table 3 2 18 6:=(concatenate (single p18) (concatenate (single p19) (concatenate (single p20) (concatenate (single p21) (concatenate (single p22) (single p23))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinFourNodes18
