import AdS4CFT3.ThermalHairPolarJointActualSourceMatrix
import AdS4CFT3.ThermalHairPolarDynamicAdvancedPacketAdapter
import AdS4CFT3.ThermalHairPolarDynamicIncomingCharacteristic

/-! # Actual joint two-column source determinant is the original nonstatic characteristic row

When the joint physical UV source coordinates are
read by two genuinely normalized advanced columns,
the existing exact canonical incoming spanning theorem
applies to their same fields. Thus a physical growing
Robin mode exists exactly at a zero of the joint
source determinant, regardless of the local
matching radius or the background/frequency domain.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Window
open scoped Topology

theorem joint_normalized_actual_source_robin_characteristic
    {X:Type*} {P:PhysicalWeylProblem} (B:WeylBackground P) (T:ReducedPhysicalTip P)
    {z:ℂ} (zn:z≠0) (U V:JointActualBoundaryColumn X) (x:X) (κ:ℝ)
    (phase:ℝ→ℂ) (nonzero:∀ᶠ r in 𝓝[>]P.R,phase r≠0)
    (decay:Tendsto phase (𝓝[>]P.R) (𝓝 0))
    {w v:ℝ→Cell} {u a:ℝ→Advanced} {t s:Advanced}
    (W:AdvancedPhysicalColumn P z (U.metric x) (U.slope x) (U.scaledPart (fun _=>P.mu) x) w phase u t)
    (V0:AdvancedPhysicalColumn P z (V.metric x) (V.slope x) (V.scaledPart (fun _=>P.mu) x) v phase a s)
    (tc:t.size=1) (tv:t.matter=0) (sc:s.size=0) (sv:s.matter=1):
    RealRobinMode P κ z↔U.robinDeterminant V (fun _=>κ) (fun _=>P.mu) x=0:=by
  let ws:Fin 2→ℝ→Cell:=![w,v]
  let m:Fin 2→ℂ:=![U.metric x,V.metric x]
  let α:Fin 2→ℂ:=![U.slope x,V.slope x]
  let β:Fin 2→ℂ:=![U.scaledPart (fun _=>P.mu) x,V.scaledPart (fun _=>P.mu) x]
  let adv:Fin 2→ℝ→Advanced:=![u,a]
  let A:Fin 2→Advanced:=![t,s]
  have pair(i:Fin 2):AdvancedPhysicalColumn P z (m i) (α i) (β i) (ws i) phase (adv i) (A i):=by
    fin_cases i
    · exact W
    · exact V0
  let N:=normalized_advanced_pair_of_columns T zn ws m α β phase nonzero decay adv A pair tc sc tv sv
  let C:=N.physicalBasis B zn
  have H:=C.robin_mode_iff_det_zero B zn κ
  have eq:C.robinDet κ=U.robinDeterminant V (fun _=>κ) (fun _=>P.mu) x:=by
    rw [C.robin_det_rows]
    rfl
  rw [←eq]
  exact H

#print axioms joint_normalized_actual_source_robin_characteristic
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
