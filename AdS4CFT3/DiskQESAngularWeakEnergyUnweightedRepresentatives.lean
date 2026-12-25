import AdS4CFT3.DiskQESAngularWeakEnergyArea

/-!
# Measurable unweighted representatives of the completed Jacobi gradient

The physical weights are strictly positive on the open disk
chart. Therefore each completed gradient vector has honest
measurable representatives obtained by dividing its two
actual L² components by the square root of the corresponding
weight. They need not be classical derivatives. Their
quadratic Jacobi density is exactly the weak energy density,
and their cross pairing with a true physical graph is exactly
the Hilbert inner product. This connects the verified exact
area expansion for integrable gradients to weak correcting
vectors while preserving the distinction between weak and
pointwise graph derivatives.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def weakUnweightedR (u : DiskEnergyHilbert) (x : ℝ×ℝ) :=u 0 x/sqrt (radialWeight x.1)
def weakUnweightedA (u : DiskEnergyHilbert) (x : ℝ×ℝ) :=u 1 x/sqrt (angularWeight x.1)

theorem weak_unweighted_radial_measurable (u : DiskEnergyHilbert):AEMeasurable (weakUnweightedR u) diskMeasure := by
  have P:Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight ang;fun_prop
  exact (Lp.aestronglyMeasurable (u 0)).aemeasurable.div ((continuous_sqrt.measurable.comp P).aemeasurable)

theorem weak_unweighted_angular_measurable (u : DiskEnergyHilbert):AEMeasurable (weakUnweightedA u) diskMeasure := by
  have P:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
  exact (Lp.aestronglyMeasurable (u 1)).aemeasurable.div ((continuous_sqrt.measurable.comp P).aemeasurable)

theorem weak_unweighted_quadratic_exact (u : DiskEnergyHilbert) :
    fullQuad (weakUnweightedR u) (weakUnweightedA u)=ᵐ[diskMeasure] weakJacobiDensity u := by
  filter_upwards [ae_actual_depth] with x X
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  unfold fullQuad quadratic weakUnweightedR weakUnweightedA weakJacobiDensity
  rw [div_pow,div_pow,sq_sqrt P.le,sq_sqrt W.le]
  field_simp [P.ne',W.ne'] <;>ring

theorem weak_unweighted_quad_integrable (u : DiskEnergyHilbert):
    Integrable (fullQuad (weakUnweightedR u) (weakUnweightedA u)) diskMeasure :=
  (weak_jacobi_density_integrable u).congr (weak_unweighted_quadratic_exact u).symm

theorem weak_unweighted_cross_actual_graph {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u : DiskEnergyHilbert):
    (∫x,fullCross (measuredGraphR h) (measuredGraphA h) (weakUnweightedR u) (weakUnweightedA u) x ∂diskMeasure)=
      inner ℝ (diskEnergyVector H) u := by
  unfold diskEnergyVector
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change _=inner ℝ ((physical_weighted_R_memLp H).toLp _) (u 0)+
    inner ℝ ((physical_weighted_A_memLp H).toLp _) (u 1)
  have R:=actual_L2_inner_real (physical_weighted_R_memLp H) (Lp.memLp (u 0))
  have A:=actual_L2_inner_real (physical_weighted_A_memLp H) (Lp.memLp (u 1))
  rw [Lp.toLp_coeFn] at R A
  rw [R,A]
  have IR:Integrable (fun x=>physicalWeightedR h x*u 0 x) diskMeasure:=(physical_weighted_R_memLp H).integrable_mul (Lp.memLp (u 0))
  have IA:Integrable (fun x=>physicalWeightedA h x*u 1 x) diskMeasure:=(physical_weighted_A_memLp H).integrable_mul (Lp.memLp (u 1))
  rw [←integral_add IR IA]
  apply integral_congr_ae
  filter_upwards [ae_actual_depth] with x X
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  unfold fullCross crossDensity weakUnweightedR weakUnweightedA physicalWeightedR physicalWeightedA
  have R:radialWeight x.1*measuredGraphR h x*(u 0 x/sqrt (radialWeight x.1)) =
      (sqrt (radialWeight x.1)*measuredGraphR h x)*u 0 x := by
    field_simp [(sqrt_pos.mpr P).ne']
    linear_combination -(measuredGraphR h x*u 0 x)*(sq_sqrt P.le)
  have A:angularWeight x.1*measuredGraphA h x*(u 1 x/sqrt (angularWeight x.1)) =
      (sqrt (angularWeight x.1)*measuredGraphA h x)*u 1 x := by
    field_simp [(sqrt_pos.mpr W).ne']
    linear_combination -(measuredGraphA h x*u 1 x)*(sq_sqrt W.le)
  rw [R,A]

#print axioms weak_unweighted_quad_integrable
#print axioms weak_unweighted_cross_actual_graph
end AdS4CFT3.DiskQES.Angular
