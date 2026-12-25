import AdS4CFT3.DiskQESAngularWeakEnergyUnweightedRepresentatives

/-!
# True weak linear Jacobi current work by its two measured derivatives

Each actual unweighted weak component gives the actual
physical linear radial or angular current. Work against
an admissible actual graph is exactly the corresponding
L² weighted-component pairing pointwise almost everywhere.
This makes separate Fourier projection of the linear and
cubic physical work legitimate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem weak_radial_current_work_ae (u : DiskEnergyHilbert) (g : ℝ→ℝ→ℝ):
    (fun x=>radialWeight x.1*weakUnweightedR u x*measuredGraphR g x)=ᵐ[diskMeasure]
      fun x=>u 0 x*physicalWeightedR g x := by
  filter_upwards [ae_actual_depth] with x X
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  unfold weakUnweightedR physicalWeightedR
  field_simp [(sqrt_pos.mpr P).ne']
  linear_combination -(u 0 x*measuredGraphR g x)*(sq_sqrt P.le)

theorem weak_angular_current_work_ae (u : DiskEnergyHilbert) (g : ℝ→ℝ→ℝ):
    (fun x=>angularWeight x.1*weakUnweightedA u x*measuredGraphA g x)=ᵐ[diskMeasure]
      fun x=>u 1 x*physicalWeightedA g x := by
  filter_upwards [ae_actual_depth] with x X
  have P:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  unfold weakUnweightedA physicalWeightedA
  field_simp [(sqrt_pos.mpr P).ne']
  linear_combination -(u 1 x*measuredGraphA g x)*(sq_sqrt P.le)

theorem weak_radial_current_work_integrable (u : DiskEnergyHilbert) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Integrable (fun x=>radialWeight x.1*weakUnweightedR u x*measuredGraphR g x) diskMeasure :=
  ((Lp.memLp (u 0)).integrable_mul (physical_weighted_R_memLp G)).congr (weak_radial_current_work_ae u g).symm

theorem weak_angular_current_work_integrable (u : DiskEnergyHilbert) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Integrable (fun x=>angularWeight x.1*weakUnweightedA u x*measuredGraphA g x) diskMeasure :=
  ((Lp.memLp (u 1)).integrable_mul (physical_weighted_A_memLp G)).congr (weak_angular_current_work_ae u g).symm

#print axioms weak_radial_current_work_integrable
#print axioms weak_angular_current_work_integrable
end AdS4CFT3.DiskQES.Angular
