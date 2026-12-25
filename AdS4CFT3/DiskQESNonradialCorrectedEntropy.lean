import AdS4CFT3.DiskQESNonradialCorrectedAreaIntegral

/-!
# The physical cubic generalized-entropy coefficient on a corrected nonradial graph

In the fixed spatial normal-graph chart, the true area contribution
is areaDefect/ε, ε=4G/L². Take an affine bulk entropy gradient j.
The displacement εh₀+ε³h₃ has, in addition to the fixed-path
quartic term, a cubic cross term from the Jacobi bilinear form
and ε³∫j h₃. If the leading graph obeys its weak sourced Jacobi
equation tested against h₃, these two cross terms cancel exactly.
The integrated cubic contribution is the same geometric quartic
as the leading fixed shape. This is the shape-induced entropy
on the perturbatively corrected graph, not an unrestricted
global nonlinear minimization or a complete G³ correction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Harmonic

def affineShapeEntropy (p q : ℝ×ℝ→ℝ) (source0 eps : ℝ) :=
  fullAreaDefect p q eps/eps+eps*source0

def correctedShapeEntropy (p q r s : ℝ×ℝ→ℝ) (source0 source3 eps : ℝ) :=
  correctedAreaDefect p q r s eps/eps+eps*source0+eps^3*source3

theorem actual_corrected_source_entropy {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure)
    (V : Integrable (fullQuartic p q) diskMeasure) (source0 source3 : ℝ):
    Tendsto (fun eps:ℝ=>(correctedShapeEntropy p q r s source0 source3 eps-
      eps*((∫x,fullQuad p q x ∂diskMeasure)+source0))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫x,fullQuartic p q x ∂diskMeasure)+
        (∫x,fullCross p q r s x ∂diskMeasure)+source3)) := by
  have L:=(full_area_quartic_limit I V).add (full_correction_limit P Q R S I J)
  have H:=(L.add_const source3).mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with eps (E:0<eps)
  unfold correctedShapeEntropy
  field_simp [E.ne'] <;>ring

theorem actual_affine_source_corrected_entropy {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure)
    (V : Integrable (fullQuartic p q) diskMeasure) (source0 source3 : ℝ)
    (weak : (∫x,fullCross p q r s x ∂diskMeasure)+source3=0):
    Tendsto (fun eps:ℝ=>(correctedShapeEntropy p q r s source0 source3 eps-
      eps*((∫x,fullQuad p q x ∂diskMeasure)+source0))/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(∫x,fullQuartic p q x ∂diskMeasure))) := by
  have H:=actual_corrected_source_entropy P Q R S I J V source0 source3
  rwa [add_assoc,weak,add_zero] at H

/-- If the weak equation holds additionally against the leading
graph itself, the coefficient of ε is precisely minus its positive
quadratic energy, and the cubic geometric contribution is nonpositive. -/
theorem actual_stationary_source_shape_entropy {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure)
    (V : Integrable (fullQuartic p q) diskMeasure) (source0 source3 : ℝ)
    (weak3 : (∫x,fullCross p q r s x ∂diskMeasure)+source3=0)
    (weak0 : 2*(∫x,fullQuad p q x ∂diskMeasure)+source0=0):
    Tendsto (fun eps:ℝ=>(correctedShapeEntropy p q r s source0 source3 eps+
      eps*(∫x,fullQuad p q x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(∫x,fullQuartic p q x ∂diskMeasure))) := by
  apply (actual_affine_source_corrected_entropy P Q R S I J V source0 source3 weak3).congr
  intro eps
  have E:(∫x,fullQuad p q x ∂diskMeasure)+source0= -(∫x,fullQuad p q x ∂diskMeasure):=by linarith only [weak0]
  rw [E];ring

theorem cubic_shape_entropy_nonpositive (p q : ℝ×ℝ→ℝ) :
    -(∫x,fullQuartic p q x ∂diskMeasure)≤0 := by
  exact neg_nonpos.mpr (integral_nonneg fun x=>quartic_nonneg _ _)

#print axioms actual_stationary_source_shape_entropy
end AdS4CFT3.DiskQES.Harmonic
