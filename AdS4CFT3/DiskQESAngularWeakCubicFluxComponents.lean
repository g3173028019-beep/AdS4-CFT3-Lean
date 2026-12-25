import AdS4CFT3.DiskQESAngularPeriodicWeakCubicPhysicalPDE

/-!
# Separately integrable true cubic weak current against physical tests

Both components of the weighted nonlinear source are actual
L² classes. Hence the radial and angular weak Euler current
work are each integrable against an admissible true graph,
not merely their combined divergence. This justifies
projection of the complete weak equation onto angular
Fourier modes by genuine Fubini.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem cubic_flux_weighted_component_radial {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (u : DiskEnergyHilbert):
    weakCubicRadialFlux h u=ᵐ[diskMeasure] fun x=>sqrt (radialWeight x.1)*(u 0 x-(cubicEnergySourceVector H B0 D) 0 x) := by
  have E:((cubicEnergySourceVector H B0 D) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      fun x=>cubicWeakMultiplier h x*physicalWeightedR h x:=
    (cubic_weighted_component_memLp H B0 D (physical_weighted_R_memLp H)).coeFn_toLp
  filter_upwards [ae_actual_depth,E] with x T X
  have P:0<radialWeight x.1:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  rw [X]
  unfold weakCubicRadialFlux weakUnweightedR physicalWeightedR
  field_simp [(sqrt_pos.mpr P).ne']
  nlinarith only [congrArg (fun z=>z*u 0 x) (sq_sqrt P.le),congrArg (fun z=>z*cubicWeakMultiplier h x*measuredGraphR h x*sqrt (radialWeight x.1)) (sq_sqrt P.le)]

theorem cubic_flux_weighted_component_angular {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (u : DiskEnergyHilbert):
    weakCubicAngularFlux h u=ᵐ[diskMeasure] fun x=>sqrt (angularWeight x.1)*(u 1 x-(cubicEnergySourceVector H B0 D) 1 x) := by
  have E:((cubicEnergySourceVector H B0 D) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      fun x=>cubicWeakMultiplier h x*physicalWeightedA h x:=
    (cubic_weighted_component_memLp H B0 D (physical_weighted_A_memLp H)).coeFn_toLp
  filter_upwards [ae_actual_depth,E] with x T X
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  rw [X]
  unfold weakCubicAngularFlux weakUnweightedA physicalWeightedA
  field_simp [(sqrt_pos.mpr W).ne']
  nlinarith only [congrArg (fun z=>z*u 1 x) (sq_sqrt W.le),congrArg (fun z=>z*cubicWeakMultiplier h x*measuredGraphA h x*sqrt (angularWeight x.1)) (sq_sqrt W.le)]

theorem cubic_flux_radial_work_integrable {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (u : DiskEnergyHilbert):
    Integrable (fun x=>weakCubicRadialFlux h u x*measuredGraphR g x) diskMeasure := by
  have M:MemLp (fun x=>u 0 x-(cubicEnergySourceVector H B0 D) 0 x) 2 diskMeasure:=
    (Lp.memLp (u 0)).sub (Lp.memLp ((cubicEnergySourceVector H B0 D) 0))
  apply (M.integrable_mul (physical_weighted_R_memLp G)).congr
  filter_upwards [cubic_flux_weighted_component_radial H B0 D u] with x X
  rw [X];unfold physicalWeightedR;simp only [Pi.mul_apply];ring

theorem cubic_flux_angular_work_integrable {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (u : DiskEnergyHilbert):
    Integrable (fun x=>weakCubicAngularFlux h u x*measuredGraphA g x) diskMeasure := by
  have M:MemLp (fun x=>u 1 x-(cubicEnergySourceVector H B0 D) 1 x) 2 diskMeasure:=
    (Lp.memLp (u 1)).sub (Lp.memLp ((cubicEnergySourceVector H B0 D) 1))
  apply (M.integrable_mul (physical_weighted_A_memLp G)).congr
  filter_upwards [cubic_flux_weighted_component_angular H B0 D u] with x X
  rw [X];unfold physicalWeightedA;simp only [Pi.mul_apply];ring

#print axioms cubic_flux_radial_work_integrable
#print axioms cubic_flux_angular_work_integrable
end AdS4CFT3.DiskQES.Angular
