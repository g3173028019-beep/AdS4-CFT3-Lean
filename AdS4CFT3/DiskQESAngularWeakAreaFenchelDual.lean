import AdS4CFT3.DiskQESAngularAreaCurrentFenchelEquality

/-!
# Exact Fenchel inequality on the actual completed physical gradient space
The candidate weighted dual current is a genuine
two-component disk L² vector. Its physical saturation
constraint is imposed almost everywhere; its exact
square-root dual density is then nonnegative and
integrable, bounded by the current quadratic density.
The actual integrated inner product is bounded by
primal area plus dual cost. Equality holds for the
actual nonlinear area gradient of every weak physical
gradient, using its precise L² representatives.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def PhysicalDualCurrentAdmissible (j : DiskEnergyHilbert):Prop:=
  ∀ᵐx ∂diskMeasure,x.1^2*((j 0 x)^2+(j 1 x)^2)≤1

def actualWeakAreaDualDensity (j : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  exactAreaDualDensity x.1 (j 0 x) (j 1 x)

def actualWeakAreaDualCost (j : DiskEnergyHilbert):ℝ:=
  ∫x,actualWeakAreaDualDensity j x ∂diskMeasure

theorem actual_weak_area_dual_density_measurable (j : DiskEnergyHilbert):
    AEStronglyMeasurable (actualWeakAreaDualDensity j) diskMeasure := by
  have R:AEMeasurable (fun x=>j 0 x) diskMeasure:=(Lp.memLp (j 0)).aestronglyMeasurable.aemeasurable
  have A:AEMeasurable (fun x=>j 1 x) diskMeasure:=(Lp.memLp (j 1)).aestronglyMeasurable.aemeasurable
  have D:=((measurable_fst.aemeasurable.pow_const (2:ℕ)).mul ((R.pow_const (2:ℕ)).add (A.pow_const (2:ℕ))))
  have Q:AEMeasurable (fun x=>1-x.1^2*((j 0 x)^2+(j 1 x)^2)) diskMeasure:=aemeasurable_const.sub D
  exact ((aemeasurable_const.sub (continuous_sqrt.measurable.comp_aemeasurable Q)).div
    (measurable_fst.aemeasurable.pow_const (2:ℕ))).aestronglyMeasurable

theorem actual_weak_area_dual_density_integrable (j : DiskEnergyHilbert) (J : PhysicalDualCurrentAdmissible j):
    Integrable (actualWeakAreaDualDensity j) diskMeasure := by
  have I:=((Lp.memLp (j 0)).integrable_sq).add ((Lp.memLp (j 1)).integrable_sq)
  apply I.mono' (actual_weak_area_dual_density_measurable j)
  filter_upwards [J,ae_actual_depth] with x A X
  change ‖exactAreaDualDensity x.1 (j 0 x) (j 1 x)‖≤(j 0 x)^2+(j 1 x)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (actual_area_fenchel_dual_nonneg X.1 A)]
  exact actual_area_fenchel_dual_bound X.1 A

theorem actual_weak_energy_pair_integral (j u : DiskEnergyHilbert):
    inner ℝ j u=∫x,(j 0 x*u 0 x+j 1 x*u 1 x) ∂diskMeasure := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  have R:=actual_L2_inner_real (Lp.memLp (j 0)) (Lp.memLp (u 0))
  have A:=actual_L2_inner_real (Lp.memLp (j 1)) (Lp.memLp (u 1))
  rw [Lp.toLp_coeFn,Lp.toLp_coeFn] at R A
  rw [R,A]
  exact (integral_add ((Lp.memLp (j 0)).integrable_mul (Lp.memLp (u 0)))
    ((Lp.memLp (j 1)).integrable_mul (Lp.memLp (u 1)))).symm

theorem actual_weak_area_fenchel_inequality (j u : DiskEnergyHilbert)
    (J : PhysicalDualCurrentAdmissible j):
    inner ℝ j u≤weakPhysicalAreaDefect u+actualWeakAreaDualCost j := by
  rw [actual_weak_energy_pair_integral]
  unfold weakPhysicalAreaDefect actualWeakAreaDualCost
  have R:=((Lp.memLp (j 0)).integrable_mul (Lp.memLp (u 0))).add
    ((Lp.memLp (j 1)).integrable_mul (Lp.memLp (u 1)))
  have A:=weak_physical_area_integrable u
  have B:=actual_weak_area_dual_density_integrable j J
  rw [←integral_add A B]
  apply integral_mono_ae R (A.add B)
  filter_upwards [J,ae_actual_depth,exact_area_primal_agrees_weak_density u] with x T X P
  change j 0 x*u 0 x+j 1 x*u 1 x≤weakPhysicalAreaDensity u x+actualWeakAreaDualDensity j x
  rw [←P]
  exact actual_area_fenchel_inequality X.1 T _ _

theorem actual_weak_area_force_vector_representatives (u : DiskEnergyHilbert):
    ((exactWeakAreaForceVector u) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      (fun x=>u 0 x/sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))) ∧
    ((exactWeakAreaForceVector u) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      (fun x=>u 1 x/sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))) := by
  have R:((exactWeakAreaForceVector u) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>exactWeakAreaDamping u x*u 0 x):=
    (exact_weak_area_component_memLp u 0).coeFn_toLp
  have A:((exactWeakAreaForceVector u) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>exactWeakAreaDamping u x*u 1 x):=
    (exact_weak_area_component_memLp u 1).coeFn_toLp
  unfold exactWeakAreaDamping at R A
  simpa only [div_eq_mul_inv,mul_comm] using And.intro R A

theorem actual_weak_area_force_vector_admissible (u : DiskEnergyHilbert):
    PhysicalDualCurrentAdmissible (exactWeakAreaForceVector u) := by
  obtain ⟨R,A⟩:=actual_weak_area_force_vector_representatives u
  filter_upwards [R,A] with x P Q
  rw [P,Q]
  exact (actual_area_current_dual_gap x.1 (u 0 x) (u 1 x)).2.le

theorem actual_weak_area_fenchel_equality (u : DiskEnergyHilbert):
    weakPhysicalAreaDefect u+actualWeakAreaDualCost (exactWeakAreaForceVector u)=inner ℝ (exactWeakAreaForceVector u) u := by
  have A:=weak_physical_area_integrable u
  have B:=actual_weak_area_dual_density_integrable _ (actual_weak_area_force_vector_admissible u)
  rw [actual_weak_energy_pair_integral]
  unfold weakPhysicalAreaDefect actualWeakAreaDualCost
  rw [←integral_add A B]
  apply integral_congr_ae
  obtain ⟨R,T⟩:=actual_weak_area_force_vector_representatives u
  filter_upwards [R,T,ae_actual_depth,exact_area_primal_agrees_weak_density u] with x P Q X G
  change weakPhysicalAreaDensity u x+exactAreaDualDensity x.1 ((exactWeakAreaForceVector u) 0 x)
    ((exactWeakAreaForceVector u) 1 x)= (exactWeakAreaForceVector u) 0 x*u 0 x+(exactWeakAreaForceVector u) 1 x*u 1 x
  rw [←G,P,Q]
  exact actual_area_current_fenchel_equality X.1 _ _

#print axioms actual_weak_area_fenchel_inequality
#print axioms actual_weak_area_fenchel_equality
end AdS4CFT3.DiskQES.Angular
