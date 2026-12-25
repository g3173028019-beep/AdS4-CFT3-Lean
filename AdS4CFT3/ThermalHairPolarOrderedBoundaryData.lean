import AdS4CFT3.ThermalHairPolarUVBFConvergence
import AdS4CFT3.ThermalHairPolarIngoingRank
import AdS4CFT3.ThermalHairPolarIngoingMetricTraces

/-!
# Horizon-to-AdS data for two original four-dimensional polar waves

The AdS end is derived for every exterior Cauchy solution, not only for
a horizon solution that already possessed some asymptotic expansion.
For the ingoing pair the resulting boundary data consist of a finite
conformal metric source and the two strong scalar BF coefficients.
No metric normal-stress response or invertibility of the two-source
matrix is inserted as a physical hypothesis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

theorem StrongBF.scale_change {v : ℝ→ℂ} {A B : ℂ} (U : StrongBF 1 v A B) {μ : ℝ} (m : 0<μ) :
    StrongBF μ v A (B+(log μ:ℂ)*A) := by
  have lg:Tendsto (fun r : ℝ=>log r) atTop atTop:=Real.tendsto_log_atTop
  have normal:Tendsto (fun r=>physicalNormal v r-A) atTop (𝓝 0):=by
    have h:=U.slope.mul ((Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp lg))
    apply (show Tendsto (fun r : ℝ=>(qCutScaleLog 1 r:ℂ)*(physicalNormal v r-A)*((log r)⁻¹:ℝ)) atTop (𝓝 0) by
      simpa only [Function.comp_def,Complex.ofReal_inv,zero_mul] using h).congr'
    filter_upwards [lg.eventually (eventually_ne_atTop 0)] with r n
    simp only [qCutScaleLog,div_one,Complex.ofReal_inv];field_simp [Complex.ofReal_ne_zero.mpr n]
  constructor
  · apply (U.response.add_const ((log μ:ℂ)*A)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
    simp [qCutScaleLog,Real.log_div p.ne' m.ne'];ring
  · apply (show Tendsto (fun r : ℝ=>(qCutScaleLog 1 r:ℂ)*(physicalNormal v r-A)-(log μ:ℂ)*(physicalNormal v r-A))
        atTop (𝓝 0) by simpa only [mul_zero,sub_zero] using U.slope.sub (normal.const_mul (log μ:ℂ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
    simp [qCutScaleLog,Real.log_div p.ne' m.ne'];ring

structure BoundaryData (μ : ℝ) (w : ℝ→Vec) (metric A B : ℂ) : Prop where
  timeMetric : Tendsto (fun r=>w r 0) atTop (𝓝 0)
  shift : Tendsto (fun r=>w r 1) atTop (𝓝 0)
  angular : Tendsto (fun r=>w r 2) atTop (𝓝 metric)
  scalar : StrongBF μ (fun r=>w r 3) A B

theorem full_boundary_data {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r) {z : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    ∃ m α β : ℂ,∀ μ : ℝ,0<μ → BoundaryData μ w m α (β+(log μ:ℂ)*α) := by
  let y:=coordinates w
  have D0:=true_bounded A F Z W
  have T:=all_transients D0
  have h:Tendsto (fun t=>y t 0) atTop (𝓝 0):=T.vanish (by decide : (0:Fin 5)≠2)
  have j:Tendsto (fun t=>y t 1) atTop (𝓝 0):=T.vanish (by decide : (1:Fin 5)≠2)
  have M:=conformal_source_limit D0
  have m:Tendsto (fun t=>w t 2) atTop (𝓝 (limUnder atTop (fun r=>y r 2))):=by
    apply (show Tendsto (fun t=>y t 2-y t 0/2) atTop (𝓝 (limUnder atTop (fun r=>y r 2))) by
      simpa only [zero_div,sub_zero] using M.sub (h.div_const 2)).congr'
    filter_upwards with r;dsimp [y,coordinates,jordan,chart,rescale];ring
  have B:=strong_BF_at_one (true_scalar_tail A F Z W)
  exact ⟨_,_,_,fun μ m0=>⟨h,j,m,B.scale_change m0⟩⟩

end AdS4CFT3.Scalar.Thermal.Polar.UV
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Real Polar Polar.Hamilton Polar.UV Polar.Ingoing
open scoped Topology

theorem actual_ordered_longitudinal_boundary (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let S:=qArealSpeed D (qThermalHessianF g γ a);let Φ:=qThermalHessianPhi g γ a
    ∀ (lam : ℝ) (z : ℂ) (w : ℝ→Vec),
    (∀ r,R<r → HasDerivAt w (dyn g γ lam D S Φ z r (w r)) r) →
    ∃ m α β : ℂ,∀ μ : ℝ,0<μ → BoundaryData μ w m α (β+(log μ:ℂ)*α) := by
  filter_upwards [actual_ordered_polar_background g γ,actual_ordered_polar_UV_rates g γ,actual_ordered_positive_redshift g γ] with a A F Z
  dsimp only;exact fun lam z w j=>full_boundary_data A F.2 (fun r h=>(Z r h).2) j

theorem actual_ordered_longitudinal_horizon_to_AdS (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let Φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re → ∀ C V : ℂ,
      ∃ (w : ℝ→Vec) (m α β : ℂ),GlobalSeed g γ R lam D S Φ τ z C V w ∧
      (∀ μ : ℝ,0<μ → BoundaryData μ w m α (β+(log μ:ℂ)*α)) := by
  filter_upwards [actual_ordered_longitudinal_ingoing g γ,actual_ordered_longitudinal_boundary g γ] with a H B
  dsimp only;intro lam z lp hz C V
  obtain ⟨w,W,_⟩:=H lam z lp hz C V
  obtain ⟨m,α,β,E⟩:=B lam z w W.radial
  exact ⟨w,m,α,β,W,E⟩

#print axioms actual_ordered_longitudinal_boundary
#print axioms actual_ordered_longitudinal_horizon_to_AdS
end AdS4CFT3.Scalar.Thermal
