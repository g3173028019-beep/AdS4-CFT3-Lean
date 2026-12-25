import AdS4CFT3.DiskQESCovariantRadialJacobiUVHeightCouplingOrder
import Mathlib.Analysis.Calculus.LHopital

/-! # Actual zero-mode normalizable UV coefficients

The actual original zero-mode radial boundary fluxes are
finite and equal the full measured axis-tail integrals.
The normalized kinetic inverse tends to diag(1,-1), and
the actual mixed height coupling is O(t²), multiplying
the actual vanishing UV height. Thus the true derivatives
divided by t² approach the correctly signed physical
boundary fluxes. The rigorous one-sided l'Hôpital
argument gives the corresponding cubic normalizable
height coefficients in the original physical chart.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem actual_quadratic_weight_vanishing_height {b v:ℝ→ℝ}
    (B:∀t∈Ioo (0:ℝ) 1,|b t|≤32*t^2)
    (V:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto (fun t=>b t/t^2*v t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have L:=V.norm.const_mul 32
  rw [norm_zero,mul_zero] at L
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  rw [norm_mul,Real.norm_eq_abs (b t/t^2),abs_div,abs_of_pos (sq_pos_of_pos T.1)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (div_le_iff₀ (sq_pos_of_pos T.1)).2 (B t T)

theorem SmallActualCovariantRadialSolution.normalized_flux_rhs_rim_scaled_limits {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v w:ℝ→ℝ) {p j:ℝ}
    (V:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0))
    (P:Tendsto (S.classicalModeSpatialFlux v w) (𝓝[>] (0:ℝ)) (𝓝 p))
    (J:Tendsto (S.classicalModeTemporalFlux v w) (𝓝[>] (0:ℝ)) (𝓝 j)):
    Tendsto (fun t=>S.normalizedClassicalFluxRHS 0 v w t/t^2) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
    Tendsto (fun t=>S.normalizedClassicalFluxRHS 1 v w t/t^2) (𝓝[>] (0:ℝ)) (𝓝 j) := by
  have A:Continuous ang:=by unfold ang;fun_prop
  have Z:Tendsto ang (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have H:=A.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    simpa [ang] using H
  have B1:=actual_quadratic_weight_vanishing_height
    (b:=fun t=>S.modeJacobiCoefficient 0 1 t/sqrt (radialWeight t))
    (fun t T=>(S.actual_uv_height_coupling_order T).1) V
  have B3:=actual_quadratic_weight_vanishing_height
    (b:=fun t=>S.modeJacobiCoefficient 0 3 t/sqrt (radialWeight t))
    (fun t T=>(S.actual_uv_height_coupling_order T).2) V
  have P0:=(P.div Z (by norm_num : (1:ℝ)≠0)).sub B1
  have J0:=(J.div Z (by norm_num : (1:ℝ)≠0)).sub B3
  rw [div_one,sub_zero] at P0 J0
  constructor
  · apply P0.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    unfold SmallActualCovariantRadialSolution.normalizedClassicalFluxRHS
    simp only [ite_true]
    have A:=ang_pos T
    have W:0<radialWeight t:=div_pos A (sq_pos_of_pos T.1)
    have E:radialWeight t*t^2=ang t:=by unfold radialWeight;field_simp [T.1.ne']
    have E0:S.classicalModeSpatialFlux v w t/radialWeight t/t^2=S.classicalModeSpatialFlux v w t/ang t:=by
      rw [div_div,E]
    rw [sub_div,E0]
    change S.classicalModeSpatialFlux v w t/ang t-
      (S.modeJacobiCoefficient 0 1 t/sqrt (radialWeight t)/t^2)*v t=_
    ring
  · apply J0.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    unfold SmallActualCovariantRadialSolution.normalizedClassicalFluxRHS
    simp only [show (1:Fin 2)≠0 by decide,ite_false]
    have A:=ang_pos T
    have W:0<radialWeight t:=div_pos A (sq_pos_of_pos T.1)
    have E:radialWeight t*t^2=ang t:=by unfold radialWeight;field_simp [T.1.ne']
    have E0:S.classicalModeTemporalFlux v w t/radialWeight t/t^2=S.classicalModeTemporalFlux v w t/ang t:=by
      rw [div_div,E]
    rw [sub_div,E0]
    change S.classicalModeTemporalFlux v w t/ang t-
      (S.modeJacobiCoefficient 0 3 t/sqrt (radialWeight t)/t^2)*v t=_
    ring

theorem SmallActualCovariantRadialSolution.actual_mode_height_rim_slope_limits {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v w:ℝ→ℝ) {p j:ℝ}
    (V:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0))
    (P:Tendsto (S.classicalModeSpatialFlux v w) (𝓝[>] (0:ℝ)) (𝓝 p))
    (J:Tendsto (S.classicalModeTemporalFlux v w) (𝓝[>] (0:ℝ)) (𝓝 j)):
    Tendsto (fun t=>deriv v t/t^2) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
    Tendsto (fun t=>deriv w t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (-j)):=by
  obtain ⟨R,T,M⟩:=S.normalized_kinetic_inverse_rim_tendsto
  obtain ⟨U,W⟩:=S.normalized_flux_rhs_rim_scaled_limits v w V P J
  have A:=(R.mul U).sub (M.mul W)
  have B:=(T.mul W).sub (M.mul U)
  rw [one_mul,zero_mul,sub_zero] at A
  rw [neg_one_mul,zero_mul,sub_zero] at B
  constructor
  · apply A.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t X
    rw [(S.classical_flux_normalized_inverse_exact v w X).1,sub_div]
    ring
  · apply B.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t X
    rw [(S.classical_flux_normalized_inverse_exact v w X).2,sub_div]
    ring

theorem actual_cubic_uv_from_scaled_slope {v:ℝ→ℝ} {p:ℝ}
    (V:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v t)
    (Z:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0))
    (L:Tendsto (fun t=>deriv v t/t^2) (𝓝[>] (0:ℝ)) (𝓝 p)):
    Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (p/3)):=by
  have H:=L.div_const 3
  have J:Tendsto (fun t=>deriv v t/(3*t^2)) (𝓝[>] (0:ℝ)) (𝓝 (p/3)):=by
    apply H.congr
    intro t
    ring
  have G:Continuous (fun t:ℝ=>t^3):=by fun_prop
  have G0:=G.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at G0
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num)
    (fun t T=>(V t T).hasDerivAt) _ _ Z G0 J
  · intro t _
    convert (hasDerivAt_id' t).fun_pow 3 using 1 <;>norm_num
  · intro t T
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ T.1.ne')

theorem SmallActualCovariantRadialSolution.actual_zero_mode_uv_coefficients {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 0 β) (S.jacobiHeightRadialMoment u 0 0 β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 0 β) (S.jacobiHeightRadialMoment u 1 0 β) w):
    let p:= -(∫t in (0:ℝ)..1,S.jacobiSpatialModeForce u 0 β t+weakPointwiseCosMoment F 0 β t)
    let j:= -(∫t in (0:ℝ)..1,weakPointwiseCosMoment J 0 β t)
    Tendsto (fun t=>deriv v t/t^2) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
    Tendsto (fun t=>deriv w t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (-j)) ∧
    Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (p/3)) ∧
    Tendsto (fun t=>w t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (-j/3)) := by
  dsimp only
  obtain ⟨_,_,_,_,V0⟩:=S.global_actual_jacobi_height_mode_energy u 0 0 β V
  obtain ⟨_,_,_,_,W0⟩:=S.global_actual_jacobi_height_mode_energy u 1 0 β W
  obtain ⟨P,Q⟩:=S.zero_mode_actual_uv_flux u F J E β V W
  obtain ⟨L,M⟩:=S.actual_mode_height_rim_slope_limits v w V0 P Q
  exact ⟨L,M,actual_cubic_uv_from_scaled_slope (fun t T=>(V.C1 t T).1) V0 L,
    actual_cubic_uv_from_scaled_slope (fun t T=>(W.C1 t T).1) W0 M⟩

#print axioms SmallActualCovariantRadialSolution.actual_zero_mode_uv_coefficients
end AdS4CFT3.DiskQES.Covariant
