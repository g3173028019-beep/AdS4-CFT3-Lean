import AdS4CFT3.MellinOddKKScalarMeshAssembly
import AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-! # Fifth radial diagonal: exact spin 2 subtraction on external charges 2–7

Each node retains all earlier radial and spin ancestors. A singleton
arithmetic proof per charge limits live kernel memory; adjacent nodes
are then concatenated into one source certificate. -/
namespace AdS4CFT3.MellinOddKKFifthSpinTwoNodes0
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate)
open MellinOddKKScalarMeshAssembly (single)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
private theorem p0:meshPoint table 4 1 0:=by decide +kernel
private theorem p1:meshPoint table 4 1 1:=by
  simp only [meshPoint,Nat.cast_one,show (1:ℚ)+2=3 by norm_num,show (1:ℕ)+2=3 by decide]
  exact MellinOddKKFifthPhysicalSlice.spin2
private theorem p2:meshPoint table 4 1 2:=by decide +kernel
private theorem p3:meshPoint table 4 1 3:=by decide +kernel
private theorem p4:meshPoint table 4 1 4:=by decide +kernel
private theorem p5:meshPoint table 4 1 5:=by decide +kernel

theorem verified:interval table 4 1 0 6:=(concatenate (single p0) (concatenate (single p1) (concatenate (single p2) (concatenate (single p3) (concatenate (single p4) (single p5))))))
#print axioms verified
end AdS4CFT3.MellinOddKKFifthSpinTwoNodes0
