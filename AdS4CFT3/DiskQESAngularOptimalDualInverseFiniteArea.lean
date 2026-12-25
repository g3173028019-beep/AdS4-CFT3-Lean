import AdS4CFT3.DiskQESAngularOptimalInverseAreaDensity

/-!
# Strict feasible affine states have an actual finite-area inverse dual field
The true optimal dual current has positive gap AE
under a strict feasible comparison. Its regularized
normalized currents converge strongly L², so a
common AE subsequence gives pointwise convergence of
the exact inverse induced-area densities. The strictly
feasible comparison's uniform actual primal area
bound and Fatou imply the optimal current's genuine
inverse area is integrable and finitely bounded.
This is not an assertion of inverse L² gradient
closure or unregularized QES attainment.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_dual_inverse_area_ae_subsequence {u : ℕ→DiskEnergyHilbert} {j : DiskEnergyHilbert}
    (L : Tendsto u atTop (𝓝 j)) (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x):
    ∃r:ℕ→ℕ,StrictMono r ∧
      ∀ᵐx ∂diskMeasure,Tendsto (fun n=>actualDualInverseAreaDensity (u (r n)) x) atTop
        (𝓝 (actualDualInverseAreaDensity j x)) := by
  have A:Tendsto (fun n=>u n 0) atTop (𝓝 (j 0)):=(PiLp.continuous_apply 2 (fun _ : Fin 2=>DiskGradientL2) 0).continuousAt.tendsto.comp L
  have B:Tendsto (fun n=>u n 1) atTop (𝓝 (j 1)):=(PiLp.continuous_apply 2 (fun _ : Fin 2=>DiskGradientL2) 1).continuousAt.tendsto.comp L
  obtain ⟨s,S,S0⟩:=(tendstoInMeasure_of_tendsto_Lp A).exists_seq_tendsto_ae
  have B0:Tendsto (fun n=>u (s n) 1) atTop (𝓝 (j 1)):=B.comp S.tendsto_atTop
  obtain ⟨r,R,R0⟩:=(tendstoInMeasure_of_tendsto_Lp B0).exists_seq_tendsto_ae
  let p:=s ∘ r
  refine ⟨p,S.comp R,?_⟩
  filter_upwards [S0,R0,G] with x X Y D
  have X0:Tendsto (fun n=>u (p n) 0 x) atTop (𝓝 (j 0 x)):=X.comp R.tendsto_atTop
  have Y0:Tendsto (fun n=>u (p n) 1 x) atTop (𝓝 (j 1 x)):=Y
  have Q:Tendsto (fun n=>actualWeakDualGap (u (p n)) x) atTop (𝓝 (actualWeakDualGap j x)):=
    tendsto_const_nhds.sub (((X0.pow 2).add (Y0.pow 2)).const_mul _)
  have T:Tendsto (fun n=>sqrt (actualWeakDualGap (u (p n)) x)) atTop (𝓝 (sqrt (actualWeakDualGap j x))):=
    continuous_sqrt.continuousAt.tendsto.comp Q
  have D0:sqrt (actualWeakDualGap j x)≠0:=(sqrt_pos.mpr D).ne'
  have M0:=X0.div T D0
  have M1:=Y0.div T D0
  have B0:Tendsto (fun n=>1+x.1^2*((actualDualInverseComponent (u (p n)) 0 x)^2+
    (actualDualInverseComponent (u (p n)) 1 x)^2)) atTop
    (𝓝 (1+x.1^2*((actualDualInverseComponent j 0 x)^2+(actualDualInverseComponent j 1 x)^2))):=
    (((M0.pow 2).add (M1.pow 2)).const_mul _).const_add 1
  exact ((continuous_sqrt.continuousAt.tendsto.comp B0).sub_const 1).div_const _

theorem actual_dual_inverse_area_fatou_of_normalized_sequence {u : ℕ→DiskEnergyHilbert}
    {j : DiskEnergyHilbert} (L : Tendsto (fun n=>exactWeakAreaForceVector (u n)) atTop (𝓝 j))
    (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x) {C : ℝ}
    (B : ∀n,weakPhysicalAreaDefect (u n)≤C):
    Integrable (actualDualInverseAreaDensity j) diskMeasure ∧
      (∫x,actualDualInverseAreaDensity j x ∂diskMeasure)≤C := by
  obtain ⟨r,R,A⟩:=actual_dual_inverse_area_ae_subsequence L G
  let f:=fun n=>actualDualInverseAreaDensity (exactWeakAreaForceVector (u (r n)))
  have N:∀ᵐx ∂diskMeasure,Tendsto (fun n=>ENNReal.ofReal (f n x)) atTop
      (𝓝 (ENNReal.ofReal (actualDualInverseAreaDensity j x))) := by
    filter_upwards [A] with x X
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp X
  have H:=lintegral_liminf_le' (u:=atTop) (μ:=diskMeasure) (f:=fun n x=>ENNReal.ofReal (f n x))
    (fun n=>ENNReal.continuous_ofReal.measurable.comp_aemeasurable (actual_dual_inverse_area_density_measurable _).aemeasurable)
  have E0:(∫⁻x,liminf (fun n=>ENNReal.ofReal (f n x)) atTop ∂diskMeasure)=
      ∫⁻x,ENNReal.ofReal (actualDualInverseAreaDensity j x) ∂diskMeasure:=by
    apply lintegral_congr_ae
    filter_upwards [N] with x X
    exact X.liminf_eq
  have E (n : ℕ):(∫⁻x,ENNReal.ofReal (f n x) ∂diskMeasure)=ENNReal.ofReal (weakPhysicalAreaDefect (u (r n))):=by
    have Z: f n=ᵐ[diskMeasure] weakPhysicalAreaDensity (u (r n)):=actual_dual_inverse_area_density_roundtrip _
    calc
      _=∫⁻x,ENNReal.ofReal (weakPhysicalAreaDensity (u (r n)) x) ∂diskMeasure:=
        lintegral_congr_ae (Z.fun_comp ENNReal.ofReal)
      _=_:=(ofReal_integral_eq_lintegral_ofReal (weak_physical_area_integrable _) (ae_of_all _ fun x=>
        (damping_bounds (weak_jacobi_density_nonneg _ x) 1 x.1).1)).symm
  have T:(liminf (fun n=>∫⁻x,ENNReal.ofReal (f n x) ∂diskMeasure) atTop)≤ENNReal.ofReal C := by
    apply liminf_le_of_frequently_le'
    exact (Eventually.of_forall fun n=>(E n).trans_le (ENNReal.ofReal_le_ofReal (B (r n)))).frequently
  rw [E0] at H
  have U:=H.trans T
  have I:Integrable (actualDualInverseAreaDensity j) diskMeasure:=
    ⟨actual_dual_inverse_area_density_measurable j,(hasFiniteIntegral_iff_ofReal (actual_dual_inverse_area_density_nonneg j)).mpr
      (U.trans_lt ENNReal.ofReal_lt_top)⟩
  have C0:0≤C:=(actual_weak_area_defect_nonneg (u 0)).trans (B 0)
  rw [←ofReal_integral_eq_lintegral_ofReal I (actual_dual_inverse_area_density_nonneg j)] at U
  exact ⟨I,(ENNReal.ofReal_le_ofReal_iff C0).mp U⟩

theorem actual_strict_feasible_optimal_inverse_finite_area {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j k : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (K : PhysicalAffineQESDualCertificate H P F eps k)
    (M : ∀w,PhysicalAffineQESDualCertificate H P F eps w→actualWeakAreaDualCost j≤actualWeakAreaDualCost w)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap k x):
    Integrable (actualDualInverseAreaDensity j) diskMeasure := by
  have G0:=actual_optimal_dual_positive_gap_of_strict_feasible H P F eps j k J K M D G
  have L: Tendsto (fun n=>exactWeakAreaForceVector (actualRegularizedPrimalSequence H P F eps n).1) atTop (𝓝 j):=
    (actual_penalized_dual_currents_converge_optimal H P F eps j J M).1
  obtain ⟨C,C0,B⟩:=actual_regularized_primal_area_uniform_bound_of_strict_feasible H P F eps k K D G
  exact (actual_dual_inverse_area_fatou_of_normalized_sequence L G0 B).1

#print axioms actual_strict_feasible_optimal_inverse_finite_area
end AdS4CFT3.DiskQES.Angular
