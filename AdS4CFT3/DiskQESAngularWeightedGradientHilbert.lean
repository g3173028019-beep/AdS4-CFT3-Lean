import AdS4CFT3.DiskQESAngularCubicWeakWork
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The actual measured weighted-gradient Hilbert realization

A physical anchored disk graph determines the two square-
integrable weighted derivatives (sqrt p ∂t h, sqrt w ∂φ h).
The two L² classes form a real Hilbert vector. Its actual
Hilbert inner product is exactly the existing measured
cross energy, with norm squared twice the physical Jacobi
energy. This realization embeds the actual physical
variational tests into a complete metric space without
asserting that every element of its closure already has a
pointwise smooth representative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

abbrev DiskGradientL2 := Lp ℝ 2 diskMeasure
abbrev DiskEnergyHilbert := PiLp 2 (fun _ : Fin 2=>DiskGradientL2)

def physicalWeightedR (h : ℝ→ℝ→ℝ) (x : ℝ×ℝ) :=sqrt (radialWeight x.1)*measuredGraphR h x
def physicalWeightedA (h : ℝ→ℝ→ℝ) (x : ℝ×ℝ) :=sqrt (angularWeight x.1)*measuredGraphA h x

theorem physical_weighted_R_memLp {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):MemLp (physicalWeightedR h) 2 diskMeasure := by
  have P:Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight ang;fun_prop
  have M:AEMeasurable (physicalWeightedR h) diskMeasure:=((continuous_sqrt.measurable.comp P).aemeasurable).mul H.measuredR
  rw [memLp_two_iff_integrable_sq M.aestronglyMeasurable]
  apply (H.finiteQuad.const_mul 2).mono' ((M.pow_const (2:ℕ)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth] with x X
  have P0:0≤radialWeight x.1:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have W0:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  unfold physicalWeightedR fullQuad quadratic
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,sq_sqrt P0]
  nlinarith only [mul_nonneg W0 (sq_nonneg (measuredGraphA h x))]

theorem physical_weighted_A_memLp {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):MemLp (physicalWeightedA h) 2 diskMeasure := by
  have P:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
  have M:AEMeasurable (physicalWeightedA h) diskMeasure:=((continuous_sqrt.measurable.comp P).aemeasurable).mul H.measuredA
  rw [memLp_two_iff_integrable_sq M.aestronglyMeasurable]
  apply (H.finiteQuad.const_mul 2).mono' ((M.pow_const (2:ℕ)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth] with x X
  have P0:0≤radialWeight x.1:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have W0:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  unfold physicalWeightedA fullQuad quadratic
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,sq_sqrt W0]
  nlinarith only [mul_nonneg P0 (sq_nonneg (measuredGraphR h x))]

def diskEnergyVector {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) : DiskEnergyHilbert :=
  WithLp.toLp 2 ![(physical_weighted_R_memLp H).toLp (physicalWeightedR h),
    (physical_weighted_A_memLp H).toLp (physicalWeightedA h)]

theorem actual_L2_inner_real {f g : ℝ×ℝ→ℝ} (F : MemLp f 2 diskMeasure) (G : MemLp g 2 diskMeasure):
    inner ℝ (F.toLp f) (G.toLp g)=∫x,f x*g x ∂diskMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.coeFn_toLp,G.coeFn_toLp] with x X Y
  rw [X,Y]
  rw [RCLike.inner_apply]
  simp [mul_comm]

theorem disk_energy_inner_exact {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    inner ℝ (diskEnergyVector H) (diskEnergyVector G)=graphCrossValue h g := by
  unfold diskEnergyVector
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change inner ℝ ((physical_weighted_R_memLp H).toLp (physicalWeightedR h)) ((physical_weighted_R_memLp G).toLp (physicalWeightedR g))+
    inner ℝ ((physical_weighted_A_memLp H).toLp (physicalWeightedA h)) ((physical_weighted_A_memLp G).toLp (physicalWeightedA g))=_
  rw [actual_L2_inner_real,actual_L2_inner_real]
  have R:Integrable (fun x=>physicalWeightedR h x*physicalWeightedR g x) diskMeasure:=
    (physical_weighted_R_memLp H).integrable_mul (physical_weighted_R_memLp G)
  have A:Integrable (fun x=>physicalWeightedA h x*physicalWeightedA g x) diskMeasure:=
    (physical_weighted_A_memLp H).integrable_mul (physical_weighted_A_memLp G)
  rw [←integral_add R A]
  unfold graphCrossValue
  apply integral_congr_ae
  filter_upwards [ae_actual_depth] with x X
  have P0:0≤radialWeight x.1:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have W0:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  unfold physicalWeightedR physicalWeightedA fullCross crossDensity
  have P1:=sq_sqrt P0
  have W1:=sq_sqrt W0
  nlinarith only [congrArg (fun r=>r*measuredGraphR h x*measuredGraphR g x) P1,
    congrArg (fun r=>r*measuredGraphA h x*measuredGraphA g x) W1]

theorem disk_energy_norm_exact {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    ‖diskEnergyVector H‖^2=2*graphQuadValue h := by
  rw [←real_inner_self_eq_norm_sq,disk_energy_inner_exact,graph_cross_self]

#print axioms disk_energy_inner_exact
#print axioms disk_energy_norm_exact
end AdS4CFT3.DiskQES.Angular
