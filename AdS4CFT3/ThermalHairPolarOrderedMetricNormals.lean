import AdS4CFT3.ThermalHairPolarUVShiftReadout
import AdS4CFT3.ThermalHairPolarOrderedBoundaryData

/-!
# Physical leading and first subleading metric data at the true AdS boundary

The three components in the original areal Regge–Wheeler representative
are not three independent boundary sources. The first shift is fixed
by the time derivative of the boundary size source; the first angular
correction cancels half the time-radial normal. All three coefficients
hold for any exterior solution, without imposing an ingoing condition.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton
open scoped Topology

structure MetricNormals (w : ℝ→Vec) (z m h : ℂ) : Prop where
  angular : Tendsto (fun r=>w r 2) atTop (𝓝 m)
  time : Tendsto (fun r : ℝ=>(r:ℂ)*w r 0) atTop (𝓝 h)
  mixed : Tendsto (fun r : ℝ=>(r:ℂ)*w r 1) atTop (𝓝 (2*z*m))
  spatial : Tendsto (fun r : ℝ=>(r:ℂ)*(w r 2-m)) atTop (𝓝 (-h/2))

theorem first_metric_readout {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r) {z : ℂ} {w : ℝ→Vec}
    (W : ∀r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    ∃ m h : ℂ,MetricNormals w z m h := by
  let y:=coordinates w
  have B:=true_bounded A F Z W
  have E:=true_metric_force A F Z W
  obtain ⟨H,_,S0⟩:=metric_normals B E
  have J:=shifted_source B E F.speed
  let m:=limUnder atTop (fun r=>y r 2)
  let h:=limUnder atTop (fun r : ℝ=>(r:ℂ)*y r 0)
  have HC:=((all_transients B).vanish (by decide : (0:Fin 5)≠2))
  have M:=conformal_source_limit B
  refine ⟨m,h,?_,H,J,?_⟩
  · apply (show Tendsto (fun r=>y r 2-y r 0/2) atTop (𝓝 m) by
      simpa only [zero_div,sub_zero] using M.sub (HC.div_const 2)).congr'
    filter_upwards with r;dsimp [m,y,coordinates,jordan,chart,rescale];ring
  · apply S0.congr'
    filter_upwards with r;dsimp [m,y,coordinates,jordan,chart,rescale];ring

end AdS4CFT3.Scalar.Thermal.Polar.UV
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Polar Polar.Hamilton Polar.UV
open scoped Topology

theorem actual_ordered_polar_metric_normals (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let Φ:=qThermalHessianPhi g γ a
    ∀ (lam : ℝ) (z : ℂ) (w : ℝ→Vec),
      (∀r,R<r → HasDerivAt w (dyn g γ lam D S Φ z r (w r)) r) → ∃ m h : ℂ,MetricNormals w z m h := by
  filter_upwards [actual_ordered_polar_background g γ,actual_ordered_polar_UV_rates g γ,actual_ordered_positive_redshift g γ] with a A F Z
  dsimp only;exact fun lam z w W=>first_metric_readout A F.2 (fun r p=>(Z r p).2) W

#print axioms actual_ordered_polar_metric_normals
end AdS4CFT3.Scalar.Thermal
