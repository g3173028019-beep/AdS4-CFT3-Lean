import AdS4CFT3.DiskQESAngularPhaseFeedbackOnShellCoefficient
import AdS4CFT3.DiskQESAngularActualPhaseFiniteCubicEntropy

/-!
# Genuine feedback on-shell weak identities on the full disk

The physical finite Fourier leading and Hessian-generated
shapes obey the full phase-resolved affine weak identity.
The geometric correcting shape's weak cancellation also
follows from its independently verified optimized affine
entropy coefficient by uniqueness of the normalized limit.
The physical sum with the second Hessian response therefore
inherits the same weak identity. The first Hessian shape
tested against itself supplies the finite feedback energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι κ : Type*}

theorem graph_cross_self (h : ℝ→ℝ→ℝ):
    graphCrossValue h h=2*graphQuadValue h := by
  unfold graphCrossValue graphQuadValue
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by unfold fullCross fullQuad crossDensity quadratic;ring

theorem graph_cross_add_right {h g b : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (G : PhysicalFiniteGraph g) (B : PhysicalFiniteGraph b):
    graphCrossValue h (sumPhysicalGraph g b)=graphCrossValue h g+graphCrossValue h b := by
  unfold graphCrossValue
  have I:=full_cross_integrable H.measuredR H.measuredA G.measuredR G.measuredA H.finiteQuad G.finiteQuad
  have J:=full_cross_integrable H.measuredR H.measuredA B.measuredR B.measuredA H.finiteQuad B.finiteQuad
  rw [←integral_add I J]
  apply integral_congr_ae
  filter_upwards [ae_actual_depth] with x X
  unfold fullCross measuredGraphR measuredGraphA
  rw [graph_radial_add G.jets B.jets X x.2,graph_angular_add G.jets B.jets X x.2]
  unfold crossDensity;ring

theorem affine_source_add_graph {F : ℝ×ℝ→ℝ} {g b : ℝ→ℝ→ℝ}
    (I : Integrable (fun x=>F x*measuredGraphHeight g x) diskMeasure)
    (J : Integrable (fun x=>F x*measuredGraphHeight b x) diskMeasure):
    affineSourceValue F (sumPhysicalGraph g b)=affineSourceValue F g+affineSourceValue F b := by
  unfold affineSourceValue
  rw [←integral_add I J]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by unfold measuredGraphHeight sumPhysicalGraph;ring

theorem phase_leading_cross_weak (r : Finset κ) (q : κ→ℕ) (β : κ→ℝ) (f : κ→ℝ→ℝ)
    (I : ∀i∈r,InteriorSource (f i)) (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    graphCrossValue (phaseFiniteLeading r q β f) (phaseFiniteLeading s n α j)+
      affineSourceValue (phaseFiniteAffineForce r q β f) (phaseFiniteLeading s n α j)=0 :=
  phase_finite_weak_cancellation r s q n β α f j (fun i=>nonnegativeLeadingResponse (n i) (j i)) I
    (fun i A=>(actual_nonnegative_leading_mode (n i) (J i A)).physical)

theorem phase_geometric_optimized_weak {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    (V : Integrable (fullQuartic (measuredGraphR h) (measuredGraphA h)) diskMeasure)
    (F : ℝ×ℝ→ℝ) (W0 : 2*graphQuadValue h+affineSourceValue F h=0)
    (T : Tendsto (fun eps:ℝ=>(finiteGraphShapeEntropy F h g eps+eps*graphQuadValue h)/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-graphQuarticValue h))):
    graphCrossValue h g+affineSourceValue F g=0 := by
  have A:=actual_corrected_source_entropy H.measuredR H.measuredA G.measuredR G.measuredA
    H.finiteQuad G.finiteQuad V (affineSourceValue F h) (affineSourceValue F g)
  have L:graphQuadValue h+affineSourceValue F h= -graphQuadValue h:=by linarith only [W0]
  change Tendsto (fun eps:ℝ=>(finiteGraphShapeEntropy F h g eps-eps*(graphQuadValue h+affineSourceValue F h))/eps^3)
    (𝓝[>] (0:ℝ)) (𝓝 (-graphQuarticValue h+graphCrossValue h g+affineSourceValue F g)) at A
  rw [L] at A
  have E:Tendsto (fun eps:ℝ=>(finiteGraphShapeEntropy F h g eps+eps*graphQuadValue h)/eps^3)
    (𝓝[>] (0:ℝ)) (𝓝 (-graphQuarticValue h+graphCrossValue h g+affineSourceValue F g)):=by
    apply A.congr;intro eps;ring
  have Z:=tendsto_nhds_unique E T
  linarith only [Z]

theorem phase_hessian_shape_self_weak (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (S : ∀i∈s,∀a∈s,M i a=M a i) (J : ∀i∈s,InteriorSource (j i))
    (h : ℝ→ℝ→ℝ):
    2*graphQuadValue (phaseHessianShape s n α j M h)+
      phaseHessianPair s n α j M h (phaseHessianShape s n α j M h)=0 := by
  let f:=fun i t=>phaseHessianCoeff s n α j M h i*j i t
  have A:=phase_hessian_force_source s n α j M h J
  have E:=phase_leading_cross_weak s n α f A s n α f A
  have K:=phase_hessian_shape_physical s n α j M h J
  change graphCrossValue (phaseHessianShape s n α j M h) (phaseHessianShape s n α j M h)+
    affineSourceValue (phaseHessianForce s n α j M h) (phaseHessianShape s n α j M h)=0 at E
  rw [graph_cross_self,phase_hessian_pair_actual_source s n α j M J h K,
    phase_hessian_pair_symmetric s n α j M S (phaseHessianShape s n α j M h) h] at E
  exact E

#print axioms phase_geometric_optimized_weak
#print axioms phase_hessian_shape_self_weak
end AdS4CFT3.DiskQES.Angular
