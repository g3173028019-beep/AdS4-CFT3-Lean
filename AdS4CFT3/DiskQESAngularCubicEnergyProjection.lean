import AdS4CFT3.DiskQESAngularWeightedGradientHilbert
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Complete weak cubic geometric correction in the physical energy closure

The actual cubic weak source is represented by the weighted
L² vector t² Q(h)·D_w h. When Q(h) is bounded it lies in
the complete physical gradient Hilbert space. Orthogonally
project this source vector onto the closed linear span of
actual physical graph gradients. The projected vector is
the unique complete weak energy-space correction: it
satisfies the cubic weak equation for every physical trial,
not just an arbitrarily chosen finite Galerkin basis.
This theorem is explicit about its remaining regularity
frontier: a pointwise C² height representative with true
nonlinear UV trace has not yet been obtained from closure.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def cubicWeakMultiplier (h : ℝ→ℝ→ℝ) (x : ℝ×ℝ) :=x.1^2*fullQuad (measuredGraphR h) (measuredGraphA h) x

theorem cubic_weak_multiplier_measurable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    AEMeasurable (cubicWeakMultiplier h) diskMeasure:=
  (measurable_fst.aemeasurable.pow_const (2:ℕ)).mul H.finiteQuad.aemeasurable

theorem cubic_weak_multiplier_bound {h : ℝ→ℝ→ℝ} {B : ℝ} (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→
    fullQuad (measuredGraphR h) (measuredGraphA h) x≤B) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    0≤cubicWeakMultiplier h x ∧ cubicWeakMultiplier h x≤B := by
  have Q:0≤fullQuad (measuredGraphR h) (measuredGraphA h) x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  have T:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
  exact ⟨mul_nonneg (sq_nonneg _) Q,(mul_le_mul T (D x X) Q zero_le_one).trans_eq (one_mul _)⟩

theorem cubic_weighted_component_memLp {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {f : ℝ×ℝ→ℝ} (F : MemLp f 2 diskMeasure):MemLp (fun x=>cubicWeakMultiplier h x*f x) 2 diskMeasure := by
  have M: AEMeasurable (fun x=>cubicWeakMultiplier h x*f x) diskMeasure:=
    (cubic_weak_multiplier_measurable H).mul F.aestronglyMeasurable.aemeasurable
  rw [memLp_two_iff_integrable_sq M.aestronglyMeasurable]
  apply ((F.integrable_sq).const_mul (B^2)).mono' ((M.pow_const (2:ℕ)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth] with x X
  obtain ⟨A,C⟩:=cubic_weak_multiplier_bound D X
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ A B0).mpr C) (sq_nonneg _)

def cubicEnergySourceVector {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B) : DiskEnergyHilbert :=
  WithLp.toLp 2 ![(cubic_weighted_component_memLp H B0 D (physical_weighted_R_memLp H)).toLp _,
    (cubic_weighted_component_memLp H B0 D (physical_weighted_A_memLp H)).toLp _]

theorem cubic_energy_source_pair_exact {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    inner ℝ (cubicEnergySourceVector H B0 D) (diskEnergyVector G)=cubicGraphWeakWork h g := by
  let R:=cubic_weighted_component_memLp H B0 D (physical_weighted_R_memLp H)
  let A:=cubic_weighted_component_memLp H B0 D (physical_weighted_A_memLp H)
  unfold cubicEnergySourceVector diskEnergyVector
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change inner ℝ (R.toLp _) ((physical_weighted_R_memLp G).toLp _)+inner ℝ (A.toLp _) ((physical_weighted_A_memLp G).toLp _)=_
  rw [actual_L2_inner_real,actual_L2_inner_real]
  have RI:Integrable (fun x=>cubicWeakMultiplier h x*physicalWeightedR h x*physicalWeightedR g x) diskMeasure:=R.integrable_mul (physical_weighted_R_memLp G)
  have AI:Integrable (fun x=>cubicWeakMultiplier h x*physicalWeightedA h x*physicalWeightedA g x) diskMeasure:=A.integrable_mul (physical_weighted_A_memLp G)
  rw [←integral_add RI AI]
  unfold cubicGraphWeakWork
  apply integral_congr_ae
  filter_upwards [ae_actual_depth] with x X
  have P0:0≤radialWeight x.1:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have W0:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  unfold cubicWeakMultiplier physicalWeightedR physicalWeightedA cubicGraphWeakDensity fullCross crossDensity
  have P1:=congrArg (fun r=>x.1^2*fullQuad (measuredGraphR h) (measuredGraphA h) x*r*measuredGraphR h x*measuredGraphR g x) (sq_sqrt P0)
  have W1:=congrArg (fun r=>x.1^2*fullQuad (measuredGraphR h) (measuredGraphA h) x*r*measuredGraphA h x*measuredGraphA g x) (sq_sqrt W0)
  nlinarith only [P1,W1]

theorem cubic_component_energy_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {f : ℝ×ℝ→ℝ} (F : MemLp f 2 diskMeasure):
    ‖(cubic_weighted_component_memLp H B0 D F).toLp _‖^2≤B^2*‖F.toLp f‖^2 := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,actual_L2_inner_real,actual_L2_inner_real,
      ←integral_const_mul]
  let R:=cubic_weighted_component_memLp H B0 D F
  apply integral_mono_ae (R.integrable_mul R) ((F.integrable_mul F).const_mul (B^2))
  filter_upwards [ae_actual_depth] with x X
  obtain ⟨P,Q⟩:=cubic_weak_multiplier_bound D X
  have A:=mul_le_mul_of_nonneg_right ((sq_le_sq₀ P B0).mpr Q) (sq_nonneg (f x))
  simp only [Pi.mul_apply]
  convert A using 1 <;>ring

theorem cubic_source_vector_norm_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    ‖cubicEnergySourceVector H B0 D‖^2≤B^2*‖diskEnergyVector H‖^2 := by
  unfold cubicEnergySourceVector diskEnergyVector
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Fin.sum_univ_two]
  change ‖(cubic_weighted_component_memLp H B0 D (physical_weighted_R_memLp H)).toLp _‖^2+
    ‖(cubic_weighted_component_memLp H B0 D (physical_weighted_A_memLp H)).toLp _‖^2≤
      B^2*(‖(physical_weighted_R_memLp H).toLp _‖^2+‖(physical_weighted_A_memLp H).toLp _‖^2)
  exact (add_le_add (cubic_component_energy_bound H B0 D (physical_weighted_R_memLp H))
    (cubic_component_energy_bound H B0 D (physical_weighted_A_memLp H))).trans_eq (by ring)

def physicalGradientClosure : Submodule ℝ DiskEnergyHilbert :=
  (Submodule.span ℝ (Set.range (fun h : {h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h}=>diskEnergyVector h.2))).topologicalClosure

instance physical_gradient_closure_complete : CompleteSpace physicalGradientClosure := by
  unfold physicalGradientClosure;infer_instance

theorem disk_energy_vector_mem_closure {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):diskEnergyVector H∈physicalGradientClosure := by
  unfold physicalGradientClosure
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨h,H⟩,rfl⟩)

def cubicCompleteWeakCorrection {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B) : DiskEnergyHilbert :=
  physicalGradientClosure.starProjection (cubicEnergySourceVector H B0 D)

theorem actual_complete_weak_correction {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    let v:=cubicCompleteWeakCorrection H B0 D
    v∈physicalGradientClosure ∧ ‖v‖^2/2≤B^2*graphQuadValue h ∧
      (∀g : ℝ→ℝ→ℝ,∀G : PhysicalFiniteGraph g,inner ℝ v (diskEnergyVector G)=cubicGraphWeakWork h g) := by
  dsimp only
  let s:=cubicEnergySourceVector H B0 D
  let v:=cubicCompleteWeakCorrection H B0 D
  have E:‖v‖≤‖s‖:=physicalGradientClosure.norm_starProjection_apply_le s
  have F:‖v‖^2≤‖s‖^2:=(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr E
  have B1:=F.trans (cubic_source_vector_norm_bound H B0 D)
  rw [disk_energy_norm_exact H] at B1
  refine ⟨physicalGradientClosure.starProjection_apply_mem s,by linarith only [B1],?_⟩
  intro g G
  change inner ℝ (physicalGradientClosure.starProjection s) (diskEnergyVector G)=_
  rw [physicalGradientClosure.inner_starProjection_left_eq_right s (diskEnergyVector G),
      physicalGradientClosure.starProjection_eq_self_iff.mpr (disk_energy_vector_mem_closure G)]
  exact cubic_energy_source_pair_exact H G B0 D

#print axioms cubic_energy_source_pair_exact
#print axioms actual_complete_weak_correction
end AdS4CFT3.DiskQES.Angular
