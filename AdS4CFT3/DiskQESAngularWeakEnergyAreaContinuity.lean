import AdS4CFT3.DiskQESAngularWeakEnergyArea

/-!
# Continuity of the exact geometric finite area in weak energy norm

Strong physical gradient convergence controls the actual
quadratic densities in L¹ by the L² Cauchy-Schwarz bound
on differences of squares. The rationalized exact area
is 1-Lipschitz in that density, so its integrated finite
shape defect converges along any physical energy
approximants, including the complete cubic correction.
This does not interchange a weak height's pointwise
physical-z cutoff with an unproved trace regularity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem disk_L2_norm_sq_integral (f : DiskGradientL2):‖f‖^2=∫x,(f x)^2 ∂diskMeasure := by
  rw [←real_inner_self_eq_norm_sq]
  have F:=Lp.memLp f
  have E:=actual_L2_inner_real F F
  rw [Lp.toLp_coeFn] at E
  simpa only [sq] using E

theorem disk_L2_abs_class_norm (f : DiskGradientL2):
    ‖((Lp.memLp f).norm).toLp (fun x=>‖f x‖)‖=‖f‖ := by
  apply le_antisymm
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,actual_L2_inner_real,disk_L2_norm_sq_integral]
    apply le_of_eq
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change ‖f x‖*‖f x‖=(f x)^2
      rw [←sq,Real.norm_eq_abs,sq_abs]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [disk_L2_norm_sq_integral,←real_inner_self_eq_norm_sq,actual_L2_inner_real]
    apply le_of_eq
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change (f x)^2=‖f x‖*‖f x‖
      rw [←sq,Real.norm_eq_abs,sq_abs]

theorem disk_L2_integral_abs_product_bound (f g : DiskGradientL2):
    (∫x,|f x*g x| ∂diskMeasure)≤‖f‖*‖g‖ := by
  have F:MemLp (fun x=>‖f x‖) 2 diskMeasure:=(Lp.memLp f).norm
  have G:MemLp (fun x=>‖g x‖) 2 diskMeasure:=(Lp.memLp g).norm
  have A:=norm_inner_le_norm (𝕜:=ℝ) (F.toLp _) (G.toLp _)
  rw [actual_L2_inner_real, disk_L2_abs_class_norm f,disk_L2_abs_class_norm g] at A
  have B:0≤∫x,‖f x‖*‖g x‖ ∂diskMeasure:=integral_nonneg fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg B] at A
  simpa only [abs_mul,Real.norm_eq_abs] using A

theorem disk_L2_integral_square_difference_bound (f g : DiskGradientL2):
    (∫x,|(f x)^2-(g x)^2| ∂diskMeasure)≤‖f-g‖*‖f+g‖ := by
  have E:(fun x=>|(f x)^2-(g x)^2|)=ᵐ[diskMeasure] fun x=>|(f-g) x*(f+g) x|:=by
    filter_upwards [Lp.coeFn_sub f g,Lp.coeFn_add f g] with x A B
    rw [A,B,Pi.sub_apply,Pi.add_apply]
    congr 1;ring
  rw [integral_congr_ae E]
  exact disk_L2_integral_abs_product_bound (f-g) (f+g)

theorem weak_area_density_difference_integral (u v : DiskEnergyHilbert):
    |weakPhysicalAreaDefect u-weakPhysicalAreaDefect v|≤
      (‖u 0-v 0‖*‖u 0+v 0‖+‖u 1-v 1‖*‖u 1+v 1‖)/2 := by
  have I:=weak_physical_area_integrable u
  have J:=weak_physical_area_integrable v
  have A:(∫x,|weakPhysicalAreaDensity u x-weakPhysicalAreaDensity v x| ∂diskMeasure)≤
      ∫x,|(u 0 x)^2-(v 0 x)^2|/2+|(u 1 x)^2-(v 1 x)^2|/2 ∂diskMeasure:=by
    have F:Integrable (fun x=>|(u 0 x)^2-(v 0 x)^2|/2) diskMeasure:=
      ((((Lp.memLp (u 0)).integrable_sq).sub ((Lp.memLp (v 0)).integrable_sq)).abs).div_const 2
    have G:Integrable (fun x=>|(u 1 x)^2-(v 1 x)^2|/2) diskMeasure:=
      ((((Lp.memLp (u 1)).integrable_sq).sub ((Lp.memLp (v 1)).integrable_sq)).abs).div_const 2
    apply integral_mono_ae (I.sub J).abs (F.add G)
    filter_upwards [weak_physical_area_density_lipschitz u v] with x X
    apply X.trans
    unfold weakJacobiDensity
    rw [show (((u 0 x)^2+(u 1 x)^2)/2 - ((v 0 x)^2+(v 1 x)^2)/2)=
      (((u 0 x)^2-(v 0 x)^2)+((u 1 x)^2-(v 1 x)^2))/2 by ring,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans_eq (by simp only [Pi.add_apply];ring)
  have B:|weakPhysicalAreaDefect u-weakPhysicalAreaDefect v|≤∫x,|weakPhysicalAreaDensity u x-weakPhysicalAreaDensity v x| ∂diskMeasure:=by
    unfold weakPhysicalAreaDefect
    rw [←integral_sub I J,←Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun x=>weakPhysicalAreaDensity u x-weakPhysicalAreaDensity v x))
  apply (B.trans A).trans
  have F:Integrable (fun x=>|(u 0 x)^2-(v 0 x)^2|/2) diskMeasure:=
    ((((Lp.memLp (u 0)).integrable_sq).sub ((Lp.memLp (v 0)).integrable_sq)).abs).div_const 2
  have G:Integrable (fun x=>|(u 1 x)^2-(v 1 x)^2|/2) diskMeasure:=
    ((((Lp.memLp (u 1)).integrable_sq).sub ((Lp.memLp (v 1)).integrable_sq)).abs).div_const 2
  rw [integral_add F G,integral_div,integral_div]
  linarith only [disk_L2_integral_square_difference_bound (u 0) (v 0),disk_L2_integral_square_difference_bound (u 1) (v 1)]

theorem weak_physical_area_continuity : Continuous weakPhysicalAreaDefect := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have C0:Continuous (fun u:DiskEnergyHilbert=>u 0):=PiLp.continuous_apply (p:=2) (β:=fun _ : Fin 2=>DiskGradientL2) 0
  have C1:Continuous (fun u:DiskEnergyHilbert=>u 1):=PiLp.continuous_apply (p:=2) (β:=fun _ : Fin 2=>DiskGradientL2) 1
  have L0:=C0.continuousAt (x:=v) |>.tendsto
  have L1:=C1.continuousAt (x:=v) |>.tendsto
  have Z0:=((L0.sub_const (v 0)).norm).mul ((L0.add_const (v 0)).norm)
  have Z1:=((L1.sub_const (v 1)).norm).mul ((L1.add_const (v 1)).norm)
  rw [sub_self,norm_zero,zero_mul] at Z0 Z1
  have Z:=(Z0.add Z1).div_const 2;rw [add_zero,zero_div] at Z
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ Z
  exact Eventually.of_forall fun u=>by rw [Real.norm_eq_abs];exact weak_area_density_difference_integral u v

theorem weak_physical_area_actual_approximation (g : ℕ→{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h})
    {v : DiskEnergyHilbert} (L : Tendsto (fun n=>diskEnergyVector (g n).2) atTop (𝓝 v)):
    Tendsto (fun n=>fullAreaDefect (measuredGraphR (g n).1) (measuredGraphA (g n).1) 1) atTop
      (𝓝 (weakPhysicalAreaDefect v)) := by
  apply (weak_physical_area_continuity.continuousAt.tendsto.comp L).congr
  intro n;exact weak_physical_area_agrees_actual (g n).2

#print axioms weak_physical_area_continuity
#print axioms weak_physical_area_actual_approximation
end AdS4CFT3.DiskQES.Angular
