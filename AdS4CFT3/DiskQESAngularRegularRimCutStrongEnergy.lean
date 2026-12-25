import AdS4CFT3.DiskQESAngularRegularRimCutPhysicalGraph
import AdS4CFT3.DiskQESAngularWeakEnergyNormFatou

/-! # Strong energy convergence of actual regular-inverse rim-cutoff graphs

No density theorem for unspecified divergence-free fields is needed
for this class. Physical graphs with genuine cubic rim trace approximate
the regular compatible inverse by dominated convergence of actual
weighted gradient squares, including the extra cutoff derivative.
This explicitly constructs membership in the complete physical
periodic variational closure.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def regularRimCutEnergyVector {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) {δ : ℝ} (D : 0<δ):DiskEnergyHilbert:=
  diskEnergyVector (regular_rim_cut_graph_admissible S D)

theorem regular_rim_cut_energy_representatives {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) {δ : ℝ} (D : 0<δ):
    (fun x=>regularRimCutEnergyVector S D 0 x)=ᵐ[diskMeasure]
      (fun x=>physicalRationalRimCut δ x.1*u 0 x+regularRimCutExtra δ R x) ∧
    (fun x=>regularRimCutEnergyVector S D 1 x)=ᵐ[diskMeasure]
      (fun x=>physicalRationalRimCut δ x.1*u 1 x) := by
  let H:=regular_rim_cut_graph_admissible S D
  constructor
  · exact ((physical_weighted_R_memLp H).coeFn_toLp).trans (regular_rim_cut_graph_weighted_radial S D)
  · exact ((physical_weighted_A_memLp H).coeFn_toLp).trans (regular_rim_cut_graph_weighted_angular S δ)

theorem regular_rim_cut_extra_sequence_limit {R : ℝ×ℝ→ℝ} {x : ℝ×ℝ} (T : 0<x.1):
    Tendsto (fun n=>regularRimCutExtra (vanishingPrimalRegularizer n) R x) atTop (𝓝 0) := by
  unfold regularRimCutExtra
  have B: Tendsto (fun n=>sqrt (radialWeight x.1)*physicalRationalRimCutDerivative (vanishingPrimalRegularizer n) x.1*
      anchoredRegularPhysicalPrimitive R x.1 x.2) atTop
      (𝓝 (sqrt (radialWeight x.1)*0*anchoredRegularPhysicalPrimitive R x.1 x.2)):=
    (tendsto_const_nhds.mul (rational_rim_cut_derivative_sequence_limit T)).mul tendsto_const_nhds
  simpa only [mul_zero,zero_mul] using B

theorem regular_rim_cut_energy_error_integrated {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) {δ : ℝ} (D : 0<δ):
    ‖regularRimCutEnergyVector S D-u‖^2 =
      ∫x,((physicalRationalRimCut δ x.1-1)*u 0 x+regularRimCutExtra δ R x)^2+
        ((physicalRationalRimCut δ x.1-1)*u 1 x)^2 ∂diskMeasure := by
  rw [←actual_weak_energy_square_density_integral]
  obtain ⟨B,C⟩:=regular_rim_cut_energy_representatives S D
  apply integral_congr_ae
  filter_upwards [B,C,Lp.coeFn_sub (regularRimCutEnergyVector S D 0) (u 0),
    Lp.coeFn_sub (regularRimCutEnergyVector S D 1) (u 1)] with x X Y Z W
  unfold actualWeakEnergySquareDensity
  change ((regularRimCutEnergyVector S D 0-u 0) x)^2+
    ((regularRimCutEnergyVector S D 1-u 1) x)^2=_
  rw [Z,W]
  simp only [Pi.sub_apply]
  rw [X,Y]
  ring

theorem regular_inverse_rim_cut_strong_energy_limit {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A):
    Tendsto (fun n=>regularRimCutEnergyVector S (vanishing_primal_regularizer_pos n)) atTop (𝓝 u) := by
  obtain ⟨m,M,H⟩:=regular_inverse_model_quadratic_rim_bound S
  let f:=fun n (x:ℝ×ℝ)=>((physicalRationalRimCut (vanishingPrimalRegularizer n) x.1-1)*u 0 x+
    regularRimCutExtra (vanishingPrimalRegularizer n) R x)^2+
    ((physicalRationalRimCut (vanishingPrimalRegularizer n) x.1-1)*u 1 x)^2
  have U (i:Fin 2):AEMeasurable (fun x=>u i x) diskMeasure:=(Lp.memLp (u i)).aestronglyMeasurable.aemeasurable
  have B: Tendsto (fun n=>∫x,f n x ∂diskMeasure) atTop (𝓝 (∫_ : ℝ×ℝ, (0:ℝ) ∂diskMeasure)):=by
    apply tendsto_integral_of_dominated_convergence (fun x:ℝ×ℝ=>2*(u 0 x)^2+2*m^2+(u 1 x)^2)
    · intro n
      have C:Measurable (fun x:ℝ×ℝ=>physicalRationalRimCut (vanishingPrimalRegularizer n) x.1 -1):=by
        unfold physicalRationalRimCut;fun_prop
      have E:Measurable (regularRimCutExtra (vanishingPrimalRegularizer n) R):=
        regular_rim_cut_extra_measurable S.radialSmooth.continuous _
      exact (((C.aemeasurable.mul (U 0)).add E.aemeasurable).pow_const (2:ℕ) |>.add
        ((C.aemeasurable.mul (U 1)).pow_const (2:ℕ))).aestronglyMeasurable
    · exact (((Lp.memLp (u 0)).integrable_sq.const_mul 2).add (integrable_const _)).add (Lp.memLp (u 1)).integrable_sq
    · intro n
      filter_upwards [ae_actual_depth] with x T
      have D:=vanishing_primal_regularizer_pos n
      have C:=rational_rim_cut_bounds D T.1.le
      have E:|regularRimCutExtra (vanishingPrimalRegularizer n) R x|≤m:=
        rational_rim_cut_extra_weighted_gradient_bound D T M (H x.1 (Ioo_subset_Icc_self T) x.2)
      have C0:|physicalRationalRimCut (vanishingPrimalRegularizer n) x.1-1|≤1:=by
        rw [abs_le];constructor <;>linarith only [C.1,C.2.1]
      rw [Real.norm_of_nonneg (by unfold f;positivity)]
      exact actual_regular_cut_weighted_square_bound C0 E M
    · filter_upwards [ae_actual_depth] with x T
      have C:Tendsto (fun n=>physicalRationalRimCut (vanishingPrimalRegularizer n) x.1-1) atTop (𝓝 0):=by
        simpa only [sub_self] using (rational_rim_cut_sequence_limit T.1).sub_const 1
      have E:=regular_rim_cut_extra_sequence_limit (R:=R) T.1
      have L:=((((C.mul_const (u 0 x)).add E).pow 2).add ((C.mul_const (u 1 x)).pow 2))
      simpa only [zero_mul,zero_add,zero_pow (by decide : (2:ℕ)≠0)] using L
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have B0:Tendsto (fun n=>‖regularRimCutEnergyVector S (vanishing_primal_regularizer_pos n)-u‖^2) atTop (𝓝 0):=by
    rw [integral_zero] at B
    exact B.congr fun n=>(regular_rim_cut_energy_error_integrated S (vanishing_primal_regularizer_pos n)).symm
  have L: Tendsto (fun n=>sqrt (‖regularRimCutEnergyVector S (vanishing_primal_regularizer_pos n)-u‖^2)) atTop (𝓝 (sqrt 0)):=
    (continuous_sqrt.tendsto 0).comp B0
  simpa [sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using L

theorem regular_compatible_inverse_mem_periodic_physical_closure {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A):
    u∈periodicPhysicalClosure H P := by
  have C:IsClosed (periodicPhysicalClosure H P : Set DiskEnergyHilbert):=
    Submodule.isClosed_topologicalClosure _
  apply C.mem_of_tendsto (regular_inverse_rim_cut_strong_energy_limit S)
  exact Eventually.of_forall fun n=>periodic_gradient_mem H P
    (regular_rim_cut_graph_admissible S (vanishing_primal_regularizer_pos n))
    (regular_inverse_rim_cut_periodic S _)

#print axioms regular_compatible_inverse_mem_periodic_physical_closure
end AdS4CFT3.DiskQES.Angular
