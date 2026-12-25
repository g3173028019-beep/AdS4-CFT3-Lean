import AdS4CFT3.DiskQESAngularWeakEnergyUnweightedRepresentatives
import AdS4CFT3.DiskQESAngularInfiniteCompactGreenMeasure

/-!
# Local unweighted Sobolev control of the true reconstructed disk height

On every compact interior radial strip the polar Jacobi
operator has genuinely positive lower and finite upper
principal coefficient bounds. Thus every finite weighted
gradient has actual unweighted radial L² control locally
and angular L² control globally. Combined with the
canonical L² height and its true local distribution
derivative tests, this is the concrete H¹-local input
for standard elliptic regularity on the true chart.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem physical_jacobi_strip_uniform_ellipticity {r s t : ℝ}
    (R : 0<r) (S : s<1) (T : t∈Icc r s) (ξ η : ℝ):
    0<min (1-s^2) 4 ∧
    min (1-s^2) 4*(ξ^2+η^2)≤radialWeight t*ξ^2+angularWeight t*η^2 ∧
    radialWeight t*ξ^2+angularWeight t*η^2≤
      max (1/r^2) (1/(r^2*(1-s^2)))*(ξ^2+η^2) := by
  obtain ⟨A,B,C,D⟩:=interior_weight_bounds R S T
  have W:=disk_angular_weight_four (show t∈Ioo (0:ℝ) 1 from ⟨R.trans_le T.1,T.2.trans_lt S⟩)
  refine ⟨lt_min A (by norm_num),?_,?_⟩
  · have L:=mul_le_mul_of_nonneg_right ((min_le_left (1-s^2) 4).trans B) (sq_nonneg ξ)
    have M:=mul_le_mul_of_nonneg_right ((min_le_right (1-s^2) 4).trans W) (sq_nonneg η)
    nlinarith only [L,M]
  · have L:=mul_le_mul_of_nonneg_right (C.trans (le_max_left (1/r^2) (1/(r^2*(1-s^2))))) (sq_nonneg ξ)
    have M:=mul_le_mul_of_nonneg_right (D.trans (le_max_right (1/r^2) (1/(r^2*(1-s^2))))) (sq_nonneg η)
    nlinarith only [L,M]

theorem weak_unweighted_radial_local_memLp (u : DiskEnergyHilbert) {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    MemLp (weakUnweightedR u) 2 (compactGreenMeasure r s) := by
  have L:=compact_green_measure_le R S
  have I:=(((Lp.memLp (u 0)).norm.const_mul (1/sqrt (1-s^2))).mono_measure L)
  apply I.mono' ((weak_unweighted_radial_measurable u).mono_measure L).aestronglyMeasurable
  filter_upwards [compact_green_ae_radial (r:=r) (s:=s)] with x X
  have E:=interior_weight_bounds R S (Ioc_subset_Icc_self X)
  have G:0<1-s^2:=E.1
  have P:0<radialWeight x.1:=G.trans_le E.2.1
  unfold weakUnweightedR
  rw [norm_div,Real.norm_of_nonneg (sqrt_nonneg _)]
  calc
    _≤‖u 0 x‖/sqrt (1-s^2):=div_le_div_of_nonneg_left (norm_nonneg _) (sqrt_pos.mpr G) (sqrt_le_sqrt E.2.1)
    _=_:=by ring

theorem weak_unweighted_angular_global_memLp (u : DiskEnergyHilbert):
    MemLp (weakUnweightedA u) 2 diskMeasure := by
  have I:MemLp (fun x=>1/2*‖u 1 x‖) 2 diskMeasure:=(Lp.memLp (u 1)).norm.const_mul (1/2)
  apply I.mono' (weak_unweighted_angular_measurable u).aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have E:2≤sqrt (angularWeight x.1):=by
    have L:=sqrt_le_sqrt (disk_angular_weight_four X)
    norm_num at L;exact L
  unfold weakUnweightedA;rw [norm_div,Real.norm_of_nonneg (sqrt_nonneg _)]
  calc
    _≤‖u 1 x‖/2:=div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) E
    _=_:=by ring

theorem reconstructed_height_unweighted_radial_distribution {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) {a b : ℝ} {ψ v : ℝ×ℝ→ℝ} (T : PhysicalRadialWeakTest a b ψ v):
    (∫x,physicalClosureHeight H U x*radialCompactTest a b v x ∂diskMeasure)+
      (∫x,weakUnweightedR u x*radialCompactTest a b ψ x ∂diskMeasure)=0 := by
  have L:=reconstructed_height_radial_weak_derivative H U T
  have A:=actual_L2_inner_real (Lp.memLp (physicalClosureHeight H U)) T.height_test
  have B:=actual_L2_inner_real (Lp.memLp (u 0)) T.gradient_test
  rw [Lp.toLp_coeFn] at A B
  rw [A,B] at L
  have E:(fun x=>u 0 x*radialWeightedCompactTest a b ψ x)=
      fun x=>weakUnweightedR u x*radialCompactTest a b ψ x:=by
    funext x
    unfold weakUnweightedR radialWeightedCompactTest radialCompactTest
    by_cases X:x.1∈Ioo a b <;>simp [Set.indicator,X] <;>ring
  rw [E] at L
  exact L

theorem reconstructed_height_unweighted_angular_distribution {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) {a b : ℝ} {ψ v : ℝ×ℝ→ℝ} (T : PhysicalAngularWeakTest a b ψ v):
    (∫x,physicalClosureHeight H U x*angularCompactTest a b v x ∂diskMeasure)+
      (∫x,weakUnweightedA u x*angularCompactTest a b ψ x ∂diskMeasure)=0 := by
  have L:=reconstructed_height_angular_weak_derivative H U T
  have A:=actual_L2_inner_real (Lp.memLp (physicalClosureHeight H U)) T.height_test
  have B:=actual_L2_inner_real (Lp.memLp (u 1)) T.gradient_test
  rw [Lp.toLp_coeFn] at A B
  rw [A,B] at L
  have E:(fun x=>u 1 x*angularWeightedCompactTest a b ψ x)=
      fun x=>weakUnweightedA u x*angularCompactTest a b ψ x:=by
    funext x
    unfold weakUnweightedA angularWeightedCompactTest angularCompactTest
    by_cases X:x.2∈Ioo a b <;>simp [Set.indicator,X] <;>ring
  rw [E] at L
  exact L

#print axioms physical_jacobi_strip_uniform_ellipticity
#print axioms weak_unweighted_radial_local_memLp
#print axioms reconstructed_height_unweighted_radial_distribution
#print axioms reconstructed_height_unweighted_angular_distribution
end AdS4CFT3.DiskQES.Angular
