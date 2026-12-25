import AdS4CFT3.AnnularRTImplicitFiber
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Both adapted polar tangent vectors are genuine velocities

The meridional fixed-angle tangent comes from a bivariate implicit
graph. The transverse fixed-row tangent comes from the local inverse
of the angle map. Together they show that the integrated coarea density
is the spatial Gram area of real curves in the unadapted immersion,
not a formal jet with unrelated entries.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.AnnularRT

def PolarJet.longV (z : PolarJet) := polarTangent z.t z.u z.angle (z.ts-z.φs*z.tx/z.φx) (z.us-z.φs*z.ux/z.φx) 0
def PolarJet.turnV (z : PolarJet) := polarTangent z.t z.u z.angle (z.tx/z.φx) (z.ux/z.φx) 1

theorem true_row_angle_tangent (m : PolarMap) {s x : ℝ} (F : ContDiffAt ℝ 1 (m.θ s) x)
    (T : DifferentiableAt ℝ (m.t s) x) (U : DifferentiableAt ℝ (m.u s) x)
    (R : (m.jet s x).φx≠0) (I : m.t s x∈Ioo (0:ℝ) 1) :
    ∃h:ℝ→ℝ,h (m.θ s x)=x ∧ (∀ᶠ b in 𝓝 (m.θ s x),m.θ s (h b)=b) ∧
      VelocityAt (fun b=>m.immersed s (h b)) (m.jet s x).turnV (m.θ s x) := by
  have Q := F.hasStrictDerivAt_deriv (by decide)
  let h := Q.localInverse (m.θ s) (deriv (m.θ s) x) x R
  have hit : h (m.θ s x)=x := (Q.eventually_left_inverse R).self_of_nhds
  have inv : ∀ᶠ b in 𝓝 (m.θ s x),m.θ s (h b)=b := Q.eventually_right_inverse R
  have dw : HasDerivAt h (deriv (m.θ s) x)⁻¹ (m.θ s x) := (Q.to_localInverse R).hasDerivAt
  have dt : HasDerivAt (fun b=>m.t s (h b)) ((m.jet s x).tx/(m.jet s x).φx) (m.θ s x) := by
    have Z := ((show HasDerivAt (m.t s) (deriv (m.t s) x) (h (m.θ s x)) from by rw [hit]; exact T.hasDerivAt).comp (m.θ s x) dw)
    exact Z.congr_deriv (by rfl)
  have du : HasDerivAt (fun b=>m.u s (h b)) ((m.jet s x).ux/(m.jet s x).φx) (m.θ s x) := by
    have Z := ((show HasDerivAt (m.u s) (deriv (m.u s) x) (h (m.θ s x)) from by rw [hit]; exact U.hasDerivAt).comp (m.θ s x) dw)
    exact Z.congr_deriv (by rfl)
  have dk := (hasDerivAt_id' (m.θ s x)).congr_of_eventuallyEq inv
  have Y := true_polar_tangent (s:=m.θ s x) (t:=fun b=>m.t s (h b)) (u:=fun b=>m.u s (h b)) (φ:=fun b=>m.θ s (h b))
    (show m.t s (h (m.θ s x))∈Ioo (0:ℝ) 1 from by rw [hit]; exact I) dt du dk
  exact ⟨h,hit,inv,by simpa only [hit,PolarMap.immersed,PolarJet.turnV,PolarMap.jet] using Y⟩

theorem regular_chart_actual_gram (m : PolarMap) {s x : ℝ}
    (F : ContDiffAt ℝ 1 (Function.uncurry m.θ) (s,x)) (T : DifferentiableAt ℝ (Function.uncurry m.t) (s,x))
    (U : DifferentiableAt ℝ (Function.uncurry m.u) (s,x)) (R : (m.jet s x).φx≠0) (I : m.t s x∈Ioo (0:ℝ) 1) :
    ∃(g h : ℝ→ℝ),g s=x ∧ h (m.θ s x)=x ∧
      (∀ᶠ z in 𝓝 (s,x),m.θ z.1 z.2=m.θ s x ↔ g z.1=z.2) ∧ (∀ᶠ b in 𝓝 (m.θ s x),m.θ s (h b)=b) ∧
      VelocityAt (fun y=>m.immersed y (g y)) (m.jet s x).longV s ∧
      VelocityAt (fun b=>m.immersed s (h b)) (m.jet s x).turnV (m.θ s x) ∧
      areaGram (m.immersed s x) (m.jet s x).longV (m.jet s x).turnV=(m.jet s x).atAngle := by
  have co : ContDiffAt ℝ 1 (fun t:ℝ=>(s,t)) x := contDiffAt_const.prodMk contDiffAt_id
  have di := co.differentiableAt (by decide)
  obtain ⟨g,hit,level,V⟩ := local_level_tangent m F T U R I
  obtain ⟨h,back,inverse,D⟩ := true_row_angle_tangent m (F.comp x co) (T.comp x di) (U.comp x di) R I
  exact ⟨g,h,hit,back,level,inverse,V,D,true_angle_area I _ _ _ _ _ _⟩

#print axioms regular_chart_actual_gram
end AdS4CFT3.AnnularRT
