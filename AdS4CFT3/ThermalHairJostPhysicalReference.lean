import AdS4CFT3.ThermalHairRobinQuadratic
import AdS4CFT3.ThermalHairJostBFCoefficients

/-!
# Connecting the geometric finite-hair Jacobi field to the UV transfer system

The reference is not a surrogate static mode or a prescribed basis of
asymptotic functions. Its original loaded areal equation and logarithmic
response and slope estimates are re-used in the complex radial pencil.
We compute initially at μ=1; the original scheme transport remains
available for any positive μ.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

def qJostRealLift (f : ℝ→ℝ) (x : ℝ) : ℂ := f x

lemma qJostRealLift_jet {f : ℝ→ℝ} {r : ℝ} (F : DifferentiableAt ℝ f r) :
    HasDerivAt (qJostRealLift f) ((deriv f r:ℝ):ℂ) r := F.hasDerivAt.ofReal_comp

lemma qJostRealLift_momentum {D F f : ℝ→ℝ} {x : ℝ} (C : DifferentiableAt ℝ f x) :
    Jost.momentum (Jost.principal (fun r=>D r*F r)) (qJostRealLift f) x=(qBFRadialMomentum D F f x:ℂ) := by
  rw [Jost.momentum,(qJostRealLift_jet C).deriv]
  unfold Jost.principal qBFRadialMomentum; push_cast; ring

lemma qJost_reference_static {R μ : ℝ} {D F U f : ℝ→ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) :
    Jost.StaticWave R 0 (fun r=>D r*F r) U (qJostRealLift f) := by
  refine ⟨fun x p=>(qJostRealLift_jet (A.mode.scalar x p)).differentiableAt,?_⟩
  intro x rx
  apply ((A.mode.equation x rx).ofReal_comp.congr_of_eventuallyEq ?_).congr_deriv
  · simp [qJostRealLift]
  · filter_upwards [Ioi_mem_nhds rx] with y p using qJostRealLift_momentum (A.mode.scalar y p)

lemma qJost_real_X (f : ℝ→ℝ) (x : ℝ) : Jost.bfX (qJostRealLift f) x=(qBFScaledX f x:ℂ) := by
  unfold Jost.bfX Jost.bfWeight qJostRealLift qBFScaledX; push_cast; rfl

lemma qJost_real_Y {f : ℝ→ℝ} {x : ℝ} (C : DifferentiableAt ℝ f x) :
    Jost.bfY (qJostRealLift f) x=(qBFScaledY f x:ℂ) := by
  rw [Jost.bfY,qJost_real_X,(qJostRealLift_jet C).deriv]
  unfold qBFScaledY Jost.bfWeight; push_cast; rfl

theorem qJost_reference_BF {R : ℝ} {D F U f : ℝ→ℝ} {z : QBFTrace} (A : QBFStabilityReference R 1 D F U f z) :
    Jost.BFTrace (qJostRealLift f) (z.source:ℂ) (z.response:ℂ) := by
  constructor
  · apply (Complex.continuous_ofReal.continuousAt.tendsto.comp A.trace.response).congr'
    filter_upwards with x
    rw [qJost_real_X]; simp [Function.comp_def,qCutScaleLog,Jost.logC]
  · have j:=Complex.continuous_ofReal.continuousAt.tendsto.comp A.trace.slope
    rw [Complex.ofReal_zero] at j; apply j.congr'
    filter_upwards [eventually_gt_atTop R] with x rx
    rw [qJost_real_Y (A.mode.scalar x rx)]; simp [Function.comp_def,qCutScaleLog,Jost.logC]

#print axioms qJost_reference_static
#print axioms qJost_reference_BF
end AdS4CFT3.Scalar.Thermal
