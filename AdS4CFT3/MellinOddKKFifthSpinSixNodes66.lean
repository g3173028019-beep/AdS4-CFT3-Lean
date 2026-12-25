import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 6 subtraction on external charges 68–72

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinSixNodes66
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p66:meshPoint table 2 3 66:=by decide +kernel
private theorem p67:meshPoint table 2 3 67:=by decide +kernel
private theorem p68:meshPoint table 2 3 68:=by decide +kernel
private theorem p69:meshPoint table 2 3 69:=by decide +kernel
private theorem p70:meshPoint table 2 3 70:=by decide +kernel

theorem verified:interval table 2 3 66 5:=(concatenate (single p66) (concatenate (single p67) (concatenate (single p68) (concatenate (single p69) (single p70)))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinSixNodes66
