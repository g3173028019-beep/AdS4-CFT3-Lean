import AdS4CFT3.DiskQESAngularFiniteModeRimSourceIntegrable
import AdS4CFT3.DiskQESAngularFiniteModeRimFluxLimit

/-!
# Actual normalizable coefficient of a finite-energy sourced Jacobi mode

The physical strong equation has shifted radial current
J=p u′−A and J′=q² w u+qB. Finite energy and zero height
trace imply near-rim integrability of the height term.
When the actual source angular current moment is
integrable and the radial source moment vanishes at the
rim, the real current itself has a finite limit, hence
the actual height has its standard physical t³
normalizable term. The theorem requires no a priori
normalizable boundary expansion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_finite_sourced_mode_normalizable {u A B : ℝ→ℝ} (q : ℕ) (U : radialC2 u)
    (L : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0))
    (I : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (EA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0))
    (EB : IntegrableOn B (Ioo (0:ℝ) (1/2)) volume)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv u x-A x)
      ((q:ℝ)^2*angularWeight t*u t+(q:ℝ)*B t) t):
    ∃ℓ:ℝ,Tendsto (fun t=>radialWeight t*deriv u t) (𝓝[>] (0:ℝ)) (𝓝 ℓ) ∧
      Tendsto (fun t=>deriv u t/t^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ) ∧
      Tendsto (fun t=>u t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)) := by
  have W:=actual_rim_height_weighted_integrable U L I
  have I0:IntegrableOn (fun t=>(q:ℝ)^2*(angularWeight t*u t)+(q:ℝ)*B t) (Ioo (0:ℝ) (1/2)) volume:=
    (W.const_mul ((q:ℝ)^2)).add (EB.const_mul (q:ℝ))
  have I1:IntervalIntegrable (fun t=>(q:ℝ)^2*angularWeight t*u t+(q:ℝ)*B t) volume 0 (1/2):=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    apply I0.congr
    exact ae_of_all _ fun _=>by ring
  have D0:∀t∈Ioo (0:ℝ) (1/2),HasDerivAt (fun x=>radialWeight x*deriv u x-A x)
      ((q:ℝ)^2*angularWeight t*u t+(q:ℝ)*B t) t:=fun t T=>D t ⟨T.1,T.2.trans (by norm_num)⟩
  obtain ⟨ℓ,J⟩:=actual_integrable_current_rim_limit (by norm_num : (0:ℝ)<1/2) D0 I1
  have F:Tendsto (fun t=>radialWeight t*deriv u t) (𝓝[>] (0:ℝ)) (𝓝 ℓ):=by
    have X:=J.add EA
    rw [add_zero] at X
    exact X.congr (fun t=>sub_add_cancel _ _)
  obtain ⟨P,Q⟩:=actual_flux_normalizable_height_coefficient U L F
  exact ⟨ℓ,F,P,Q⟩

#print axioms actual_finite_sourced_mode_normalizable
end AdS4CFT3.DiskQES.Angular
