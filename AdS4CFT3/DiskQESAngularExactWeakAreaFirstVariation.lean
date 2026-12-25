import AdS4CFT3.DiskQESAngularExactWeakAreaDirectionalDensity
import AdS4CFT3.DiskQESAngularWeakAreaNormLipschitz

/-!
# Exact complete weak physical RT area first variation
Differentiate the true nonpolynomial square-root area along
an actual complete gradient line. Representatives are used
only under the physical measure, so all L² addition/scaling
equalities are justified almost everywhere. The integrated
derivative follows from a genuine integrable local product
bound, not from assuming smooth graphs or generic
differentiability of an abstract entropy functional.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualWeakAreaDirectionalDensity (u v : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ :=
  actualAreaLineForce x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) 0

def actualWeakAreaDirectionalVariation (u v : DiskEnergyHilbert):ℝ :=
  ∫x,actualWeakAreaDirectionalDensity u v x ∂diskMeasure

theorem actual_weak_area_line_integral_exact (u v : DiskEnergyHilbert) (s : ℝ):
    weakPhysicalAreaDefect (u+s • v)=
      ∫x,actualAreaLineDensity x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) s ∂diskMeasure := by
  unfold weakPhysicalAreaDefect
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (u 0) (s • v 0),Lp.coeFn_add (u 1) (s • v 1),
    Lp.coeFn_smul s (v 0),Lp.coeFn_smul s (v 1)] with x R A SR SA
  unfold weakPhysicalAreaDensity weakJacobiDensity actualAreaLineDensity
  change damped 1 x.1 ((((u 0+s • v 0:DiskGradientL2) x)^2+
    ((u 1+s • v 1:DiskGradientL2) x)^2)/2)=_
  rw [R,A,Pi.add_apply,Pi.add_apply,SR,SA,Pi.smul_apply,Pi.smul_apply]
  rfl

theorem actual_weak_area_first_variation (u v : DiskEnergyHilbert):
    HasDerivAt (fun s:ℝ=>weakPhysicalAreaDefect (u+s • v)) (actualWeakAreaDirectionalVariation u v) 0 := by
  let F:=fun s:ℝ=>fun x:ℝ×ℝ=>actualAreaLineDensity x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) s
  let G:=fun s:ℝ=>fun x:ℝ×ℝ=>actualAreaLineForce x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) s
  let B:=fun x:ℝ×ℝ=>(|u 0 x|+|v 0 x|)*|v 0 x|+(|u 1 x|+|v 1 x|)*|v 1 x|
  have U0:AEMeasurable (fun x=>u 0 x) diskMeasure:=(Lp.memLp (u 0)).aestronglyMeasurable.aemeasurable
  have U1:AEMeasurable (fun x=>u 1 x) diskMeasure:=(Lp.memLp (u 1)).aestronglyMeasurable.aemeasurable
  have V0:AEMeasurable (fun x=>v 0 x) diskMeasure:=(Lp.memLp (v 0)).aestronglyMeasurable.aemeasurable
  have V1:AEMeasurable (fun x=>v 1 x) diskMeasure:=(Lp.memLp (v 1)).aestronglyMeasurable.aemeasurable
  have C0:∀s:ℝ,AEMeasurable (fun x=>((u 0 x+s*v 0 x)^2+(u 1 x+s*v 1 x)^2)/2) diskMeasure:=fun s=>
    ((((U0.add (aemeasurable_const.mul V0)).pow_const (2:ℕ)).add
      ((U1.add (aemeasurable_const.mul V1)).pow_const (2:ℕ))).div_const 2)
  have FM:∀s:ℝ,AEStronglyMeasurable (F s) diskMeasure:=fun s=>
    ((damped_cont 1).measurable.comp_aemeasurable (measurable_fst.aemeasurable.prodMk (C0 s))).aestronglyMeasurable
  have FI:Integrable (F 0) diskMeasure:=by
    have E:(F 0)=weakPhysicalAreaDensity u:=by
      funext x
      unfold F actualAreaLineDensity weakPhysicalAreaDensity weakJacobiDensity
      simp
    rw [E]
    exact weak_physical_area_integrable u
  have GM:AEStronglyMeasurable (G 0) diskMeasure:=by
    unfold G actualAreaLineForce
    simp only [zero_mul,add_zero]
    have P:AEMeasurable (fun x:ℝ×ℝ=>1+x.1^2*((u 0 x)^2+(u 1 x)^2)) diskMeasure:=
      aemeasurable_const.add ((measurable_fst.aemeasurable.pow_const (2:ℕ)).mul
        ((U0.pow_const (2:ℕ)).add (U1.pow_const (2:ℕ))))
    exact (((U0.mul V0).add (U1.mul V1)).div (continuous_sqrt.measurable.comp_aemeasurable P)).aestronglyMeasurable
  have BI:Integrable B diskMeasure:=by
    have I:=(((Lp.memLp (u 0)).norm.add (Lp.memLp (v 0)).norm).integrable_mul (Lp.memLp (v 0)).norm)
    have J:=(((Lp.memLp (u 1)).norm.add (Lp.memLp (v 1)).norm).integrable_mul (Lp.memLp (v 1)).norm)
    convert I.add J using 1
  have GB:∀ᵐx ∂diskMeasure,∀s∈Ioo (-1:ℝ) 1,‖G s x‖≤B x:=ae_of_all _ fun x s S=>by
    rw [Real.norm_eq_abs]
    exact actual_area_line_force_bound x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) s
      (abs_le.mpr ⟨S.1.le,S.2.le⟩)
  have GD:∀ᵐx ∂diskMeasure,∀s∈Ioo (-1:ℝ) 1,HasDerivAt (fun s=>F s x) (G s x) s:=by
    filter_upwards [ae_actual_depth] with x X
    intro s S
    exact actual_area_line_density_derivative X.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) s
  obtain ⟨GI,L⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall FM) FI GM GB BI GD
  change HasDerivAt (fun s:ℝ=>∫x,F s x ∂diskMeasure) (actualWeakAreaDirectionalVariation u v) 0 at L
  have E:(fun s:ℝ=>weakPhysicalAreaDefect (u+s • v))=(fun s:ℝ=>∫x,F s x ∂diskMeasure):=by
    funext s
    exact actual_weak_area_line_integral_exact u v s
  rw [E]
  exact L

#print axioms actual_weak_area_first_variation
end AdS4CFT3.DiskQES.Angular
