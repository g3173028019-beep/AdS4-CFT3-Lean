import AdS4CFT3.ThermalHairPolarJointActualSourceMatrix
import AdS4CFT3.ThermalHairPolarDynamicStaticUVMetricTrace

/-! # Actual joint source column is exactly the complete original physical boundary packet

The joint determinant theorem reads the literal
metric and strong BF traces by cofinal subtraction
of its physical Jordan state. At each individual
parameter, apply the old actual real ray full
Brown--York and BF theorem with its stationary Cauchy
vector held constant in an auxiliary spectral germ.
The auxiliary constant germ is used only to recover
the individual true boundary packet, at that exact
frequency. No continuity of an independently chosen
analytic source family is needed or asserted. All
three joint source coordinates are definitionally
the same old physical terminal values.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer UniformBoundary DynamicChart UVScale
open scoped Topology

theorem actual_joint_physical_column_full_trace
    {X:Type*} {a g γ l μ:ℝ} {d s Z φ p:ℝ→ℝ}
    (H:RealExterior a d s Z φ p g) (D:ArealDensity a γ d s Z p)
    (F:GeometricRates d s Z φ p) (mp:0<μ) (x:X)
    (z:ℂ) (v:Cell) (y:X→ℝ→Cell)
    (Y:∀r,y x r=physicalState r (H.chart.solution γ l z v r)):
    let Q:=JointActualBoundaryColumn.ofWave y
    let w:=H.chart.solution γ l z v
    (∃h j:ℂ,MetricTrace z w (Q.metric x) h j)∧
    BFPacket (dynBFLog μ) dynBFWeight (realLift s) w (Q.slope x) (Q.scaledPart (fun _=>μ) x):=by
  let data:ℂ→Cell:=fun _=>v
  let w:=H.chart.solution γ l z v
  let q:=H.propagated γ l data
  let Q:=JointActualBoundaryColumn.ofWave y
  have A:AnalyticAt ℂ data z:=analyticAt_const
  have M:=H.actual_full_metric_static_readouts (l:=l) D F A
  have B:=H.actual_analytic_BF_and_metric_source F γ l A mp
  have E(r:ℝ):q z r=y x r:=(Y r).symm
  have M0:terminal (angularTrace q) z=Q.metric x:=by
    change limUnder atTop (fun r=>angularTrace q r z)=limUnder atTop (jointAngularTrace y x)
    congr 1
    funext r;exact congrArg (fun u:Cell=>u 2) (E r)
  have A0:terminal (slopeTrace q) z=Q.slope x:=by
    change limUnder atTop (fun r=>slopeTrace q r z)=limUnder atTop (jointBFSlopeTrace y x)
    congr 1
    funext r;dsimp [slopeTrace,jointBFSlopeTrace];rw [E r]
  have B0:terminal (valueTrace q) z=Q.finitePart x:=by
    change limUnder atTop (fun r=>valueTrace q r z)=limUnder atTop (jointBFValueTrace y x)
    congr 1
    funext r;dsimp [valueTrace,slopeTrace,jointBFValueTrace,jointBFSlopeTrace];rw [E r]
  have C:scalePart μ q z=Q.scaledPart (fun _=>μ) x:=by
    unfold scalePart JointActualBoundaryColumn.scaledPart;rw [A0,B0]
  have mt:=M.2.2.self_of_nhds
  have bf:=B.2.2.2.self_of_nhds
  refine ⟨⟨terminal (shearCut q) z,terminal (momentumCut d s q) z,?_⟩,?_⟩
  · change MetricTrace z w (terminal (angularTrace q) z) (terminal (shearCut q) z) (terminal (momentumCut d s q) z) at mt
    rw [M0] at mt
    exact mt
  · have F0:BFPacket (dynBFLog μ) dynBFWeight (realLift s) w (terminal (slopeTrace q) z) (scalePart μ q z):=bf.2
    rw [A0,C] at F0
    exact F0

#print axioms actual_joint_physical_column_full_trace
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
