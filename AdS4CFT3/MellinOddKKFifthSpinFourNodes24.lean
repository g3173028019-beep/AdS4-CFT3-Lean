import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 4 subtraction on external charges 26–31

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinFourNodes24
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p24:meshPoint table 3 2 24:=by decide +kernel
private theorem p25:meshPoint table 3 2 25:=by decide +kernel
private theorem p26:meshPoint table 3 2 26:=by decide +kernel
private theorem p27:meshPoint table 3 2 27:=by decide +kernel
private theorem p28:meshPoint table 3 2 28:=by decide +kernel
private theorem p29:meshPoint table 3 2 29:=by decide +kernel

theorem verified:interval table 3 2 24 6:=(concatenate (single p24) (concatenate (single p25) (concatenate (single p26) (concatenate (single p27) (concatenate (single p28) (single p29))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinFourNodes24
