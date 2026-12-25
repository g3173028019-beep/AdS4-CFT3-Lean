import AdS4CFT3.DiskQESAngularExactAreaLineHessian
import AdS4CFT3.DiskQESAngularExactWeakAreaStrictMonotonicity
import AdS4CFT3.DiskQESAngularWeakEnergyAreaContinuity

/-!
# Actual second variation of exact nonpolynomial area on weak physical gradient lines
The second derivative under the genuine physical disk
integral is justified by the integrable squared trial
gradient bound, uniform in the line parameter. Therefore
even for an arbitrary complete physical weak gradient
vector, each physical directional second derivative is
the integrated true square-root Hessian, without a
pointwise smoothness premise on the trial vector.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualWeakAreaSecondDensity (u v : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ :=
  actualAreaLineHessian x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) 0

def actualWeakAreaSecondVariation (u v : DiskEnergyHilbert):ℝ :=
  ∫x,actualWeakAreaSecondDensity u v x ∂diskMeasure

theorem actual_weak_area_line_force_integral (u v : DiskEnergyHilbert) (s : ℝ):
    actualWeakAreaDirectionalVariation (u+s • v) v=
      ∫x,actualAreaLineForce x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) s ∂diskMeasure := by
  unfold actualWeakAreaDirectionalVariation
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (u 0) (s • v 0),Lp.coeFn_add (u 1) (s • v 1),
    Lp.coeFn_smul s (v 0),Lp.coeFn_smul s (v 1)] with x A B C D
  unfold actualWeakAreaDirectionalDensity actualAreaLineForce
  simp only [zero_mul,add_zero]
  change (((u 0+s • v 0:DiskGradientL2) x)*(v 0 x)+((u 1+s • v 1:DiskGradientL2) x)*(v 1 x))/
    sqrt (1+x.1^2*(((u 0+s • v 0:DiskGradientL2) x)^2+((u 1+s • v 1:DiskGradientL2) x)^2))=_
  rw [A,B,Pi.add_apply,Pi.add_apply,C,D,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]

theorem actual_weak_area_deriv_on_line (u v : DiskEnergyHilbert) (s : ℝ):
    deriv (fun c:ℝ=>weakPhysicalAreaDefect (u+c • v)) s=actualWeakAreaDirectionalVariation (u+s • v) v := by
  have H:HasDerivAt (fun c:ℝ=>weakPhysicalAreaDefect (u+s • v+c • v))
      (actualWeakAreaDirectionalVariation (u+s • v) v) (s-s):=by
    rw [sub_self]
    exact actual_weak_area_first_variation (u+s • v) v
  have H0:HasDerivAt (fun c:ℝ=>c-s) 1 s:=(hasDerivAt_id s).sub_const s
  have D:=H.comp_of_eq s H0 rfl
  have E:(fun c:ℝ=>weakPhysicalAreaDefect (u+s • v+(c-s) • v))=
      (fun c=>weakPhysicalAreaDefect (u+c • v)):=by
    funext c
    congr 1
    module
  change HasDerivAt (fun c:ℝ=>weakPhysicalAreaDefect (u+s • v+(c-s) • v))
    (actualWeakAreaDirectionalVariation (u+s • v) v*1) s at D
  rw [E,mul_one] at D
  exact D.deriv

theorem actual_weak_area_second_density_integrable (u v : DiskEnergyHilbert):
    Integrable (actualWeakAreaSecondDensity u v) diskMeasure := by
  have U0:AEMeasurable (fun x=>u 0 x) diskMeasure:=(Lp.memLp (u 0)).aestronglyMeasurable.aemeasurable
  have U1:AEMeasurable (fun x=>u 1 x) diskMeasure:=(Lp.memLp (u 1)).aestronglyMeasurable.aemeasurable
  have V0:AEMeasurable (fun x=>v 0 x) diskMeasure:=(Lp.memLp (v 0)).aestronglyMeasurable.aemeasurable
  have V1:AEMeasurable (fun x=>v 1 x) diskMeasure:=(Lp.memLp (v 1)).aestronglyMeasurable.aemeasurable
  have T:AEMeasurable (fun x:ℝ×ℝ=>x.1) diskMeasure:=measurable_fst.aemeasurable
  have J:Integrable (fun x=>(v 0 x)^2+(v 1 x)^2) diskMeasure:=
    (Lp.memLp (v 0)).integrable_sq.add (Lp.memLp (v 1)).integrable_sq
  apply J.mono'
  · unfold actualWeakAreaSecondDensity actualAreaLineHessian
    simp only [zero_mul,add_zero]
    have N:=((V0.pow_const (2:ℕ)).add (V1.pow_const (2:ℕ))).add
      ((T.pow_const (2:ℕ)).mul (((U0.mul V1).sub (U1.mul V0)).pow_const (2:ℕ)))
    have E:AEMeasurable (fun x:ℝ×ℝ=>1+x.1^2*((u 0 x)^2+(u 1 x)^2)) diskMeasure:=
      aemeasurable_const.add ((T.pow_const (2:ℕ)).mul ((U0.pow_const (2:ℕ)).add (U1.pow_const (2:ℕ))))
    exact (N.div ((continuous_sqrt.measurable.comp_aemeasurable E).pow_const (3:ℕ))).aestronglyMeasurable
  · exact ae_of_all _ fun x=>by
      unfold actualWeakAreaSecondDensity
      rw [Real.norm_eq_abs,abs_of_nonneg (actual_area_line_hessian_nonneg _ _ _ _ _ _)]
      exact actual_area_line_hessian_upper _ _ _ _ _ _

theorem actual_weak_area_second_variation (u v : DiskEnergyHilbert):
    HasDerivAt (fun s:ℝ=>deriv (fun c:ℝ=>weakPhysicalAreaDefect (u+c • v)) s)
      (actualWeakAreaSecondVariation u v) 0 := by
  let F:=fun s:ℝ=>fun x:ℝ×ℝ=>actualAreaLineForce x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) s
  let G:=fun s:ℝ=>fun x:ℝ×ℝ=>actualAreaLineHessian x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) s
  let B:=fun x:ℝ×ℝ=>(v 0 x)^2+(v 1 x)^2
  have U0:AEMeasurable (fun x=>u 0 x) diskMeasure:=(Lp.memLp (u 0)).aestronglyMeasurable.aemeasurable
  have U1:AEMeasurable (fun x=>u 1 x) diskMeasure:=(Lp.memLp (u 1)).aestronglyMeasurable.aemeasurable
  have V0:AEMeasurable (fun x=>v 0 x) diskMeasure:=(Lp.memLp (v 0)).aestronglyMeasurable.aemeasurable
  have V1:AEMeasurable (fun x=>v 1 x) diskMeasure:=(Lp.memLp (v 1)).aestronglyMeasurable.aemeasurable
  have T:AEMeasurable (fun x:ℝ×ℝ=>x.1) diskMeasure:=measurable_fst.aemeasurable
  have FM:∀s:ℝ,AEStronglyMeasurable (F s) diskMeasure:=by
    intro s
    unfold F actualAreaLineForce
    have R:AEMeasurable (fun x=>u 0 x+s*v 0 x) diskMeasure:=U0.add (aemeasurable_const.mul V0)
    have A:AEMeasurable (fun x=>u 1 x+s*v 1 x) diskMeasure:=U1.add (aemeasurable_const.mul V1)
    have E:AEMeasurable (fun x:ℝ×ℝ=>1+x.1^2*((u 0 x+s*v 0 x)^2+(u 1 x+s*v 1 x)^2)) diskMeasure:=
      aemeasurable_const.add ((T.pow_const (2:ℕ)).mul ((R.pow_const (2:ℕ)).add (A.pow_const (2:ℕ))))
    exact (((R.mul V0).add (A.mul V1)).div (continuous_sqrt.measurable.comp_aemeasurable E)).aestronglyMeasurable
  have FI:Integrable (F 0) diskMeasure:=exact_weak_area_directional_density_integrable u v
  have GI:Integrable (G 0) diskMeasure:=actual_weak_area_second_density_integrable u v
  have BI:Integrable B diskMeasure:=(Lp.memLp (v 0)).integrable_sq.add (Lp.memLp (v 1)).integrable_sq
  have GB:∀ᵐx ∂diskMeasure,∀s∈Ioo (-1:ℝ) 1,‖G s x‖≤B x:=ae_of_all _ fun x s Q=>by
    unfold G B
    rw [Real.norm_eq_abs,abs_of_nonneg (actual_area_line_hessian_nonneg _ _ _ _ _ _)]
    exact actual_area_line_hessian_upper _ _ _ _ _ _
  have GD:∀ᵐx ∂diskMeasure,∀s∈Ioo (-1:ℝ) 1,HasDerivAt (fun s=>F s x) (G s x) s:=
    ae_of_all _ fun x s Q=>actual_area_line_force_derivative _ _ _ _ _ _
  obtain ⟨_,L⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall FM) FI GI.aestronglyMeasurable GB BI GD
  have E:(fun s:ℝ=>deriv (fun c:ℝ=>weakPhysicalAreaDefect (u+c • v)) s)=(fun s:ℝ=>∫x,F s x ∂diskMeasure):=by
    funext s
    rw [actual_weak_area_deriv_on_line,actual_weak_area_line_force_integral]
  rw [E]
  exact L

#print axioms actual_weak_area_second_density_integrable
#print axioms actual_weak_area_second_variation
end AdS4CFT3.DiskQES.Angular
