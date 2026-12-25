import AdS4CFT3.DiskQESAngularDualPointwiseLineDerivative

/-!
# Actual integrated dual first variation in a bounded scaled direction
For a dual current with uniform positive gap and an
actual bounded-scaled weighted L² perturbation,
a signed physical line remains admissible. The true
nonlinear dual cost differentiates along this line by
genuine dominated differentiation under the actual
disk measure. Its derivative is the complete L²
inner product with the genuine inverse gradient.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_weak_dual_line_density_exact (j w : DiskEnergyHilbert) (s : ℝ):
    actualWeakAreaDualCost (j+s • w)=∫x:ℝ×ℝ,
      exactAreaDualDensity x.1 (j 0 x+s*w 0 x) (j 1 x+s*w 1 x) ∂diskMeasure := by
  unfold actualWeakAreaDualCost
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (j 0) (s • w 0),Lp.coeFn_add (j 1) (s • w 1),
    Lp.coeFn_smul s (w 0),Lp.coeFn_smul s (w 1)] with x R A U V
  unfold actualWeakAreaDualDensity
  change exactAreaDualDensity x.1 ((j 0+s • w 0:DiskGradientL2) x) ((j 1+s • w 1:DiskGradientL2) x)=_
  rw [R,A,Pi.add_apply,Pi.add_apply,U,V,Pi.smul_apply,Pi.smul_apply]
  rfl

theorem actual_weak_dual_first_variation {j w : DiskEnergyHilbert} {δ M : ℝ}
    (D : 0<δ) (J : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x) (W : boundedScaledDualVariation w M):
    HasDerivAt (fun s:ℝ=>actualWeakAreaDualCost (j+s • w))
      (inner ℝ (actualWeakDualInverseGradient j D J) w) 0 := by
  let η:=min 1 (δ/(8*(M+1)))
  have η0:0<η:=actual_dual_variation_window_positive D W.1
  let f:=fun (s:ℝ) (x:ℝ×ℝ)=>exactAreaDualDensity x.1 (j 0 x+s*w 0 x) (j 1 x+s*w 1 x)
  let g:=fun (s:ℝ) (x:ℝ×ℝ)=>actualAreaDualLineForce x.1 (j 0 x) (j 1 x) (w 0 x) (w 1 x) s
  let b:=fun x:ℝ×ℝ=>((|j 0 x|+|w 0 x|)*|w 0 x|+(|j 1 x|+|w 1 x|)*|w 1 x|)/sqrt (δ/2)
  have J0:PhysicalDualCurrentAdmissible j:=by
    filter_upwards [J] with x X
    unfold actualWeakDualGap at X
    linarith only [X,D]
  have FM:∀s:ℝ,AEStronglyMeasurable (f s) diskMeasure:=by
    intro s
    have E:actualWeakAreaDualDensity (j+s • w)=ᵐ[diskMeasure] f s:=by
      filter_upwards [Lp.coeFn_add (j 0) (s • w 0),Lp.coeFn_add (j 1) (s • w 1),
        Lp.coeFn_smul s (w 0),Lp.coeFn_smul s (w 1)] with x R T U V
      unfold actualWeakAreaDualDensity f
      change exactAreaDualDensity x.1 ((j 0+s • w 0:DiskGradientL2) x) ((j 1+s • w 1:DiskGradientL2) x)=_
      rw [R,T,Pi.add_apply,Pi.add_apply,U,V,Pi.smul_apply,Pi.smul_apply]
      rfl
    exact (actual_weak_area_dual_density_measurable (j+s • w)).congr E
  have FI:Integrable (f 0) diskMeasure:=by
    have E:f 0=actualWeakAreaDualDensity j:=by
      funext x
      unfold f actualWeakAreaDualDensity
      simp only [zero_mul,add_zero]
    rw [E]
    exact actual_weak_area_dual_density_integrable j J0
  have GM:AEStronglyMeasurable (g 0) diskMeasure:=by
    have R:AEMeasurable (fun x=>j 0 x) diskMeasure:=(Lp.memLp (j 0)).aestronglyMeasurable.aemeasurable
    have T:AEMeasurable (fun x=>j 1 x) diskMeasure:=(Lp.memLp (j 1)).aestronglyMeasurable.aemeasurable
    have A:AEMeasurable (fun x=>w 0 x) diskMeasure:=(Lp.memLp (w 0)).aestronglyMeasurable.aemeasurable
    have B:AEMeasurable (fun x=>w 1 x) diskMeasure:=(Lp.memLp (w 1)).aestronglyMeasurable.aemeasurable
    unfold g actualAreaDualLineForce
    simp only [zero_mul,add_zero]
    exact (((R.mul A).add (T.mul B)).div (continuous_sqrt.measurable.comp_aemeasurable
      (actual_weak_dual_gap_measurable j))).aestronglyMeasurable
  have BI:Integrable b diskMeasure:=by
    have I:=(((Lp.memLp (j 0)).norm.add (Lp.memLp (w 0)).norm).integrable_mul (Lp.memLp (w 0)).norm)
    have L:=(((Lp.memLp (j 1)).norm.add (Lp.memLp (w 1)).norm).integrable_mul (Lp.memLp (w 1)).norm)
    exact (I.add L).div_const _
  have G0:∀ᵐx ∂diskMeasure,∀s∈Ioo (-η) η,
      δ/2≤1-x.1^2*((j 0 x+s*w 0 x)^2+(j 1 x+s*w 1 x)^2):=by
    filter_upwards [J,W.2] with x A B
    intro s S
    have S1:|s|≤η:=abs_le.mpr ⟨S.1.le,S.2.le⟩
    have S2:|s|≤1:=S1.trans (min_le_left _ _)
    have E:|s| *M≤δ/8:=by
      have S3:|s|≤δ/(8*(M+1)):=S1.trans (min_le_right _ _)
      have F:|s| *(8*(M+1))≤δ:=(le_div_iff₀ (mul_pos (by norm_num) (by linarith only [W.1]))).mp S3
      nlinarith only [F,abs_nonneg s]
    exact actual_dual_line_gap_bound D A W.1 B S2 E
  have GB:∀ᵐx ∂diskMeasure,∀s∈Ioo (-η) η,‖g s x‖≤b x:=by
    filter_upwards [G0] with x X
    intro s S
    rw [Real.norm_eq_abs]
    exact actual_area_dual_line_force_bound (by positivity : 0<δ/2) (X s S)
      ((abs_le.mpr ⟨S.1.le,S.2.le⟩).trans (min_le_left _ _))
  have GD:∀ᵐx ∂diskMeasure,∀s∈Ioo (-η) η,HasDerivAt (fun c=>f c x) (g s x) s:=by
    filter_upwards [G0,ae_actual_depth] with x X T
    intro s S
    exact actual_area_dual_line_derivative T.1 _ _ _ _ _ ((show 0<δ/2 by positivity).trans_le (X s S))
  obtain ⟨GI,L⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (neg_neg_of_pos η0) η0) (Eventually.of_forall FM) FI GM GB BI GD
  have U:(fun s:ℝ=>actualWeakAreaDualCost (j+s • w))=fun s:ℝ=>∫x,f s x ∂diskMeasure:=
    funext fun s=>actual_weak_dual_line_density_exact j w s
  rw [U]
  have E:(∫x,g 0 x ∂diskMeasure)=inner ℝ (actualWeakDualInverseGradient j D J) w:=by
    rw [actual_weak_energy_pair_integral]
    apply integral_congr_ae
    obtain ⟨R,A⟩:=actual_weak_dual_inverse_representatives j D J
    filter_upwards [R,A] with x X Y
    rw [X,Y]
    unfold g actualAreaDualLineForce actualWeakDualGap
    simp only [zero_mul,add_zero]
    ring
  rwa [E] at L

#print axioms actual_weak_dual_first_variation
end AdS4CFT3.DiskQES.Angular
