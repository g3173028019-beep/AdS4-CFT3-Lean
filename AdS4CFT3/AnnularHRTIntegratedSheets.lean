import AdS4CFT3.AnnularHRTLorentzGram
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Genuine integrated spacelike graph lifts

Each template is a parametrized spatial patch; its tangent vectors are
computed from the coordinate derivatives, not assigned independent
weights. Lifting changes the area via the Lorentzian Gram determinant.
Measurability of the lifted density and finite raw spatial area suffice
for integrability, including near null tangencies. Countably many
positive-area charts can be combined without a uniform chart bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.AnnularHRT
open AdS4CFT3.AnnularRT

def coordinateVelocity (f : ℝ→UpperCoord) (s : ℝ) : UpperCoord :=
  ⟨deriv (fun a=>(f a).x) s,deriv (fun a=>(f a).y) s,deriv (fun a=>(f a).z) s⟩

def CurveRegular (f : ℝ→UpperCoord) (s : ℝ) : Prop :=
  DifferentiableAt ℝ (fun a=>(f a).x) s ∧ DifferentiableAt ℝ (fun a=>(f a).y) s ∧ DifferentiableAt ℝ (fun a=>(f a).z) s

theorem coordinate_velocity_correct {f : ℝ→UpperCoord} {s : ℝ} (D : CurveRegular f s) :
    VelocityAt f (coordinateVelocity f s) s := ⟨D.1.hasDerivAt,D.2.1.hasDerivAt,D.2.2.hasDerivAt⟩

structure ParamSheet where
  point : ℝ→ℝ→UpperCoord
  region : Set (ℝ×ℝ)
  measurable : MeasurableSet region
  regular : ∀q∈region,CurveRegular (fun s=>point s q.2) q.1 ∧ CurveRegular (point q.1) q.2
  upper : ∀q∈region,0<(point q.1 q.2).z

def ParamSheet.v (P : ParamSheet) (q : ℝ×ℝ) := coordinateVelocity (fun s=>P.point s q.2) q.1
def ParamSheet.w (P : ParamSheet) (q : ℝ×ℝ) := coordinateVelocity (P.point q.1) q.2
def ParamSheet.spatialDensity (P : ParamSheet) (q : ℝ×ℝ) := areaGram (P.point q.1 q.2) (P.v q) (P.w q)
def ParamSheet.graphDensity (P : ParamSheet) (T : TimeGraph) (q : ℝ×ℝ) := T.density (P.point q.1 q.2) (P.v q) (P.w q)
def ParamSheet.spatialArea (P : ParamSheet) := ∫q in P.region,P.spatialDensity q
def ParamSheet.graphArea (P : ParamSheet) (T : TimeGraph) := ∫q in P.region,P.graphDensity T q
def ParamSheet.measurableLift (P : ParamSheet) (T : TimeGraph) := AEStronglyMeasurable (P.graphDensity T) (volume.restrict P.region)

theorem ParamSheet.lift_tangents (P : ParamSheet) (T : TimeGraph) {q : ℝ×ℝ} (Q : q∈P.region) :
    EventVelocityAt (fun s=>T.lift (P.point s q.2)) (T.push (P.point q.1 q.2) (P.v q)) q.1 ∧
    EventVelocityAt (fun x=>T.lift (P.point q.1 x)) (T.push (P.point q.1 q.2) (P.w q)) q.2 :=
  ⟨actual_lift_velocity T (coordinate_velocity_correct (P.regular q Q).1) (P.upper q Q),
   actual_lift_velocity T (coordinate_velocity_correct (P.regular q Q).2) (P.upper q Q)⟩

theorem ParamSheet.graph_nonnegative (P : ParamSheet) (T : TimeGraph) (q : ℝ×ℝ) : 0≤P.graphDensity T q := sqrt_nonneg _
theorem ParamSheet.density_le (P : ParamSheet) (T : TimeGraph) {q : ℝ×ℝ} (Q : q∈P.region) : P.graphDensity T q≤P.spatialDensity q :=
  projected_area_upper T (P.upper q Q) _ _

theorem ParamSheet.lift_integrable (P : ParamSheet) (T : TimeGraph) (raw : IntegrableOn P.spatialDensity P.region)
    (H : P.measurableLift T) : IntegrableOn (P.graphDensity T) P.region :=
  raw.mono' H ((ae_restrict_mem P.measurable).mono (fun q Q=>by
    change ‖P.graphDensity T q‖≤P.spatialDensity q
    rw [Real.norm_eq_abs,abs_of_nonneg (P.graph_nonnegative T q)]; exact P.density_le T Q))

theorem ParamSheet.integrated_projection (P : ParamSheet) (T : TimeGraph) (raw : IntegrableOn P.spatialDensity P.region)
    (H : P.measurableLift T) : P.graphArea T≤P.spatialArea :=
  integral_mono_ae (P.lift_integrable T raw H) raw ((ae_restrict_mem P.measurable).mono (fun _ Q=>P.density_le T Q))

theorem ParamSheet.static_identification (P : ParamSheet) (t : ℝ) :
    P.graphDensity (levelTime t)=ᵐ[volume.restrict P.region] P.spatialDensity :=
  (ae_restrict_mem P.measurable).mono (fun q Q=>stationary_graph_area t (P.upper q Q) (P.v q) (P.w q))

structure ChartedSheet where
  chart : ℕ→ParamSheet
  finiteChart : ∀i,IntegrableOn (chart i).spatialDensity (chart i).region
  finiteArea : Summable (fun i=>(chart i).spatialArea)

def ChartedSheet.spatialArea (S : ChartedSheet) := ∑'i,(S.chart i).spatialArea
def ChartedSheet.graphArea (S : ChartedSheet) (T : TimeGraph) := ∑'i,(S.chart i).graphArea T
def ChartedSheet.admits (S : ChartedSheet) (T : TimeGraph) := ∀i,(S.chart i).measurableLift T

theorem ChartedSheet.summable_lift (S : ChartedSheet) (T : TimeGraph) (A : S.admits T) :
    Summable (fun i=>(S.chart i).graphArea T) :=
  Summable.of_nonneg_of_le (fun i=>integral_nonneg ((S.chart i).graph_nonnegative T))
    (fun i=>(S.chart i).integrated_projection T (S.finiteChart i) (A i)) S.finiteArea

theorem ChartedSheet.area_comparison (S : ChartedSheet) (T : TimeGraph) (A : S.admits T) : S.graphArea T≤S.spatialArea :=
  (S.summable_lift T A).tsum_le_tsum (fun i=>(S.chart i).integrated_projection T (S.finiteChart i) (A i)) S.finiteArea

theorem ChartedSheet.graph_nonneg (S : ChartedSheet) (T : TimeGraph) : 0≤S.graphArea T :=
  tsum_nonneg (fun i=>integral_nonneg ((S.chart i).graph_nonnegative T))

theorem ChartedSheet.spatial_nonneg (S : ChartedSheet) : 0≤S.spatialArea :=
  tsum_nonneg (fun _=>integral_nonneg (fun _=>sqrt_nonneg _))

theorem ChartedSheet.static_admissible (S : ChartedSheet) (t : ℝ) : S.admits (levelTime t) :=
  fun i=>(S.finiteChart i).1.congr ((S.chart i).static_identification t).symm

theorem ChartedSheet.static_value (S : ChartedSheet) (t : ℝ) : S.graphArea (levelTime t)=S.spatialArea :=
  tsum_congr (fun i=>integral_congr_ae ((S.chart i).static_identification t))

#print axioms ChartedSheet.area_comparison
#print axioms ChartedSheet.static_value
end AdS4CFT3.AnnularHRT
