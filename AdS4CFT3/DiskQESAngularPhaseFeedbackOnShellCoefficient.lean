import AdS4CFT3.DiskQESAngularPhaseFeedbackBulkPolynomial
import AdS4CFT3.DiskQESNonradialFeedbackAreaExpansion

/-!
# On-shell cubic nonradial entropy coefficient with bulk Hessian

The actual physical three-coefficient area and bulk entropy
expansions yield the stationary coefficient
−ε Q(h)+ε² 〈h,Kh〉/2−ε³[Q(k)+P(h)]+o(ε³).
Here Q is the true full measured geometric quadratic energy,
P its full quartic, and k is the actual first Hessian-induced
shape. The weak Green identities remove the first/third
shape cross energy and combine the second shape energy with
the nonlocal Hessian term. This derives the physical feedback
contribution rather than discarding it in an affine model.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def graphQuadValue (h : ℝ→ℝ→ℝ) :=
  ∫x,fullQuad (measuredGraphR h) (measuredGraphA h) x ∂diskMeasure
def graphQuarticValue (h : ℝ→ℝ→ℝ) :=
  ∫x,fullQuartic (measuredGraphR h) (measuredGraphA h) x ∂diskMeasure
def graphCrossValue (h g : ℝ→ℝ→ℝ) :=
  ∫x,fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g) x ∂diskMeasure

theorem feedback_full_area_actual_graph {h k l : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l) (eps : ℝ):
    fullAreaDefect (measuredGraphR (feedbackGraph h k l eps)) (measuredGraphA (feedbackGraph h k l eps)) 1=
      feedbackFullArea (measuredGraphR h) (measuredGraphA h) (measuredGraphR k) (measuredGraphA k)
        (measuredGraphR l) (measuredGraphA l) eps := by
  unfold fullAreaDefect feedbackFullArea
  apply integral_congr_ae
  filter_upwards [ae_actual_depth] with x X
  unfold measuredGraphR measuredGraphA feedbackFullR
  rw [feedback_graph_radial H.jets K.jets L.jets X x.2 eps,feedback_graph_angular H.jets K.jets L.jets X x.2 eps]
  simp only [one_mul,feedbackScaledR,feedbackScaledA]

theorem phase_feedback_stationary_cubic_coefficient (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (S : ∀i∈s,∀a∈s,M i a=M a i) (J : ∀i∈s,InteriorSource (j i))
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l)
    {F : ℝ×ℝ→ℝ}
    (I : Integrable (fun x=>F x*measuredGraphHeight h x) diskMeasure)
    (IK : Integrable (fun x=>F x*measuredGraphHeight k x) diskMeasure)
    (IL : Integrable (fun x=>F x*measuredGraphHeight l x) diskMeasure)
    {C D : ℝ} (C0 : 0≤C) (D0 : 0≤D)
    (HC : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤C)
    (HD : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR k) (measuredGraphA k) x≤D)
    (W0 : 2*graphQuadValue h+affineSourceValue F h=0)
    (W1 : graphCrossValue h k+affineSourceValue F k=0)
    (W2 : graphCrossValue h l+affineSourceValue F l=0)
    (WK : 2*graphQuadValue k+phaseHessianPair s n α j M h k=0):
    Tendsto (fun eps:ℝ=>(phaseFeedbackShapeEntropy s n α j M F (feedbackGraph h k l eps) eps+
      eps*graphQuadValue h-eps^2*phaseHessianPair s n α j M h h/2)/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(graphQuadValue k+graphQuarticValue h))) := by
  have A:=feedback_full_area_expansion H.measuredR H.measuredA K.measuredR K.measuredA L.measuredR L.measuredA
    H.finiteQuad K.finiteQuad L.finiteQuad C0 D0 HC HD
  have B:=feedback_bulk_entropy_cubic_limit s n α j M S J H K L I IK IL
  have U:=((A.add B).mono_left (nhdsGT_le_nhdsNE (0:ℝ)))
  have E:graphQuadValue k+graphCrossValue h l-graphQuarticValue h+
      (affineSourceValue F l+phaseHessianPair s n α j M h k)= -(graphQuadValue k+graphQuarticValue h):=
    by linarith only [WK,W2]
  change Tendsto _ _ (𝓝 (graphQuadValue k+graphCrossValue h l-graphQuarticValue h+
      (affineSourceValue F l+phaseHessianPair s n α j M h k))) at U
  rw [E] at U
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with eps (T:0<eps)
  unfold phaseFeedbackShapeEntropy
  rw [feedback_full_area_actual_graph H K L eps]
  have F0:affineSourceValue F h= -2*graphQuadValue h:=by linarith only [W0]
  have F1:affineSourceValue F k= -graphCrossValue h k:=by linarith only [W1]
  rw [F0,F1]
  unfold graphQuadValue graphCrossValue
  field_simp [T.ne'] <;>ring

#print axioms feedback_full_area_actual_graph
#print axioms phase_feedback_stationary_cubic_coefficient
end AdS4CFT3.DiskQES.Angular
