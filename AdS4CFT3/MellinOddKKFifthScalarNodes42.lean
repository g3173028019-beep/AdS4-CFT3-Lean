import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 0 subtraction on external charges 44–49

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthScalarNodes42
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p42:meshPoint table 5 0 42:=by decide +kernel
private theorem p43:meshPoint table 5 0 43:=by decide +kernel
private theorem p44:meshPoint table 5 0 44:=by decide +kernel
private theorem p45:meshPoint table 5 0 45:=by decide +kernel
private theorem p46:meshPoint table 5 0 46:=by decide +kernel
private theorem p47:meshPoint table 5 0 47:=by decide +kernel

theorem verified:interval table 5 0 42 6:=(concatenate (single p42) (concatenate (single p43) (concatenate (single p44) (concatenate (single p45) (concatenate (single p46) (single p47))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthScalarNodes42
