import AdS4CFT3.DiskQESAngularWeakDualMidpoint
import AdS4CFT3.DiskQESAngularScaledSlopeClosedLimit

/-!
# Actual strong limit of admissible dual currents and lower cost semicontinuity
The actual weighted L² saturation disk is closed
under strong energy limits by a common almost-
everywhere convergent subsequence of both components.
All affine weak divergence constraints are continuous.
The dual cost obeys Fatou lower semicontinuity along
every strongly convergent sequence whose costs
converge, since its representative is nonnegative
and pointwise continuous even at saturation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_weak_dual_density_nonneg_ae (j : DiskEnergyHilbert) (J : PhysicalDualCurrentAdmissible j):
    0≤ᵐ[diskMeasure] actualWeakAreaDualDensity j := by
  filter_upwards [J,ae_actual_depth] with x T X
  exact actual_area_fenchel_dual_nonneg X.1 T

theorem actual_weak_dual_cost_nonneg (j : DiskEnergyHilbert) (J : PhysicalDualCurrentAdmissible j):
    0≤actualWeakAreaDualCost j:=integral_nonneg_of_ae (actual_weak_dual_density_nonneg_ae j J)

theorem actual_affine_dual_certificate_strong_limit {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    {j : ℕ→DiskEnergyHilbert} {v : DiskEnergyHilbert} (L : Tendsto j atTop (𝓝 v))
    (J : ∀n,PhysicalAffineQESDualCertificate H P F eps (j n)):
    PhysicalAffineQESDualCertificate H P F eps v := by
  refine ⟨actual_scaled_slope_bound_strong_limit L (fun n=>(J n).1),?_⟩
  intro w
  have A:= (L.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=w.1))).add_const
    (eps*inner ℝ F (periodicHeightOperator H P w))
  have B:Tendsto (fun n=>inner ℝ (j n) w.1+eps*inner ℝ F (periodicHeightOperator H P w)) atTop (𝓝 0):=
    tendsto_const_nhds.congr (fun n=>(J n).2 w |>.symm)
  exact tendsto_nhds_unique A B

theorem actual_weak_dual_cost_lower_semicont_of_cost_limit {j : ℕ→DiskEnergyHilbert}
    {v : DiskEnergyHilbert} {c : ℝ} (L : Tendsto j atTop (𝓝 v))
    (J : ∀n,PhysicalDualCurrentAdmissible (j n))
    (C : Tendsto (fun n=>actualWeakAreaDualCost (j n)) atTop (𝓝 c)):
    actualWeakAreaDualCost v≤c := by
  have V:PhysicalDualCurrentAdmissible v:=actual_scaled_slope_bound_strong_limit L J
  have A:Tendsto (fun n=>j n 0) atTop (𝓝 (v 0)):=(PiLp.continuous_apply 2 (fun _ : Fin 2=>DiskGradientL2) 0).continuousAt.tendsto.comp L
  have B:Tendsto (fun n=>j n 1) atTop (𝓝 (v 1)):=(PiLp.continuous_apply 2 (fun _ : Fin 2=>DiskGradientL2) 1).continuousAt.tendsto.comp L
  obtain ⟨s,S,S0⟩:=(tendstoInMeasure_of_tendsto_Lp A).exists_seq_tendsto_ae
  have B0:Tendsto (fun n=>j (s n) 1) atTop (𝓝 (v 1)):=B.comp S.tendsto_atTop
  obtain ⟨r,R,R0⟩:=(tendstoInMeasure_of_tendsto_Lp B0).exists_seq_tendsto_ae
  let k:=fun n=>j (s (r n))
  have N:∀ᵐx ∂diskMeasure,Tendsto (fun n=>ENNReal.ofReal (actualWeakAreaDualDensity (k n) x)) atTop
      (𝓝 (ENNReal.ofReal (actualWeakAreaDualDensity v x))) := by
    filter_upwards [S0,R0] with x U W
    have U0:=U.comp R.tendsto_atTop
    have W0:=W
    have E:Tendsto (fun n=>1-x.1^2*((k n 0 x)^2+(k n 1 x)^2)) atTop
      (𝓝 (1-x.1^2*((v 0 x)^2+(v 1 x)^2))):=tendsto_const_nhds.sub (((U0.pow 2).add (W0.pow 2)).const_mul _)
    have G:=continuous_sqrt.continuousAt.tendsto.comp E
    have D: Tendsto (fun n=>actualWeakAreaDualDensity (k n) x) atTop (𝓝 (actualWeakAreaDualDensity v x)):=
      (tendsto_const_nhds.sub G).div_const _
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp D
  have C0:Tendsto (fun n=>actualWeakAreaDualCost (k n)) atTop (𝓝 c):=C.comp (S.tendsto_atTop.comp R.tendsto_atTop)
  have D0:Tendsto (fun n=>ENNReal.ofReal (actualWeakAreaDualCost (k n))) atTop (𝓝 (ENNReal.ofReal c)):=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp C0
  have H:=lintegral_liminf_le' (u:=atTop) (μ:=diskMeasure) (f:=fun n x=>ENNReal.ofReal (actualWeakAreaDualDensity (k n) x))
    (fun n=>ENNReal.continuous_ofReal.measurable.comp_aemeasurable (actual_weak_area_dual_density_measurable (k n)).aemeasurable)
  have E0:(∫⁻x,liminf (fun n=>ENNReal.ofReal (actualWeakAreaDualDensity (k n) x)) atTop ∂diskMeasure)=
    ENNReal.ofReal (actualWeakAreaDualCost v):=by
    unfold actualWeakAreaDualCost
    rw [ofReal_integral_eq_lintegral_ofReal (actual_weak_area_dual_density_integrable v V) (actual_weak_dual_density_nonneg_ae v V)]
    apply lintegral_congr_ae
    filter_upwards [N] with x X
    exact X.liminf_eq
  have E1:(fun n=>∫⁻x,ENNReal.ofReal (actualWeakAreaDualDensity (k n) x) ∂diskMeasure)=
    fun n=>ENNReal.ofReal (actualWeakAreaDualCost (k n)):=by
    funext n
    exact (ofReal_integral_eq_lintegral_ofReal
      (actual_weak_area_dual_density_integrable _ (J _)) (actual_weak_dual_density_nonneg_ae _ (J _))).symm
  rw [E0,E1,D0.liminf_eq] at H
  have C1:0≤c:=ge_of_tendsto C (Eventually.of_forall fun n=>actual_weak_dual_cost_nonneg _ (J n))
  exact (ENNReal.ofReal_le_ofReal_iff C1).mp H

#print axioms actual_affine_dual_certificate_strong_limit
#print axioms actual_weak_dual_cost_lower_semicont_of_cost_limit
end AdS4CFT3.DiskQES.Angular
