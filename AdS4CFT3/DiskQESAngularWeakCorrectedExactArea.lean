import AdS4CFT3.DiskQESAngularWeakEnergyUnweightedRepresentatives
import AdS4CFT3.DiskQESAngularWeakCubicCorrectedEntropy

/-!
# Exact corrected geometric area written in completed physical gradients

For the actual leading physical graph h and arbitrary weak
finite-energy correcting vector u, the correctly scaled
weighted vector ε D_w h+ε³u has the actual rationalized
area defect of the corresponding unweighted gradient
representatives. The equality is an exact measured
identity on the physical chart. Consequently the already
verified nonlinear area expansion for arbitrary measurable
finite-energy gradients can be applied to the true weak
cubic response, rather than only to a smooth correcting
graph or an arbitrary approximation sequence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem weak_corrected_radial_component {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u : DiskEnergyHilbert) (eps : ℝ):
    ((weakCubicCorrectedVector H u eps) 0 : ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      fun x=>eps*physicalWeightedR h x+eps^3*u 0 x := by
  let w:DiskGradientL2:= (diskEnergyVector H) 0
  change ((eps • w+eps^3 • u 0 : DiskGradientL2):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] _
  filter_upwards [Lp.coeFn_add (eps•w) (eps^3•u 0),Lp.coeFn_smul eps w,Lp.coeFn_smul (eps^3) (u 0),
    (physical_weighted_R_memLp H).coeFn_toLp] with x A B C D
  rw [A,Pi.add_apply,B,C,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change eps*((physical_weighted_R_memLp H).toLp (physicalWeightedR h)) x+eps^3*u 0 x=_
  rw [D]

theorem weak_corrected_angular_component {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u : DiskEnergyHilbert) (eps : ℝ):
    ((weakCubicCorrectedVector H u eps) 1 : ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      fun x=>eps*physicalWeightedA h x+eps^3*u 1 x := by
  let w:DiskGradientL2:= (diskEnergyVector H) 1
  change ((eps • w+eps^3 • u 1 : DiskGradientL2):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] _
  filter_upwards [Lp.coeFn_add (eps•w) (eps^3•u 1),Lp.coeFn_smul eps w,Lp.coeFn_smul (eps^3) (u 1),
    (physical_weighted_A_memLp H).coeFn_toLp] with x A B C D
  rw [A,Pi.add_apply,B,C,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change eps*((physical_weighted_A_memLp H).toLp (physicalWeightedA h)) x+eps^3*u 1 x=_
  rw [D]

theorem weak_corrected_area_exact {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u : DiskEnergyHilbert) (eps : ℝ):
    weakPhysicalAreaDefect (weakCubicCorrectedVector H u eps)=
      correctedAreaDefect (measuredGraphR h) (measuredGraphA h) (weakUnweightedR u) (weakUnweightedA u) eps := by
  unfold weakPhysicalAreaDefect correctedAreaDefect fullAreaDefect
  apply integral_congr_ae
  filter_upwards [ae_actual_depth,weak_corrected_radial_component H u eps,weak_corrected_angular_component H u eps] with x X R A
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  have E:=area_damped X 1 (eps*(measuredGraphR h x+eps^2*weakUnweightedR u x))
    (eps*(measuredGraphA h x+eps^2*weakUnweightedA u x))
  simp only [one_pow,one_mul] at E
  rw [E];unfold weakPhysicalAreaDensity weakJacobiDensity
  rw [R,A]
  congr 1
  unfold quadratic physicalWeightedR physicalWeightedA weakUnweightedR weakUnweightedA
  have R0:sqrt (radialWeight x.1)*(eps*(measuredGraphR h x+eps^2*(u 0 x/sqrt (radialWeight x.1))))=
      eps*(sqrt (radialWeight x.1)*measuredGraphR h x)+eps^3*u 0 x:=by
    field_simp [(sqrt_pos.mpr P).ne'] <;> ring
  have A0:sqrt (angularWeight x.1)*(eps*(measuredGraphA h x+eps^2*(u 1 x/sqrt (angularWeight x.1))))=
      eps*(sqrt (angularWeight x.1)*measuredGraphA h x)+eps^3*u 1 x:=by
    field_simp [(sqrt_pos.mpr W).ne'] <;> ring
  rw [←R0,←A0,mul_pow (sqrt (radialWeight x.1)),mul_pow (sqrt (angularWeight x.1)),sq_sqrt P.le,sq_sqrt W.le]

#print axioms weak_corrected_area_exact
end AdS4CFT3.DiskQES.Angular
