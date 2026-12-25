import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! # Schwarz reflection on an actual crossing disk
If an analytic function and its reflected analytic function
agree on the open right-half overlap, the identity principle
extends the equality throughout the symmetric disk. Used for
true normalized real-coefficient RN chart response.
-/
noncomputable section
open Real Complex Set Filter Metric
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

lemma analytic_reflection_crossing_disk {F:ℂ→ℂ} {R:ℝ} (R0:0<R)
    (FA:AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (C:∀z∈ball (0:ℂ) R,0<z.re→F (conj z)=conj (F z)):
    ∀z∈ball (0:ℂ) R,F (conj z)=conj (F z):=by
  let G:=fun z=>conj (F (conj z))
  have Ref:∀{z:ℂ},z∈ball (0:ℂ) R→conj z∈ball (0:ℂ) R:=by
    intro z Z
    simpa only [mem_ball,dist_zero_right,norm_conj] using Z
  have GD:DifferentiableOn ℂ G (ball 0 R):=by
    intro z Z
    have D:HasDerivAt F (deriv F (conj z)) (conj z):=(FA _ (Ref Z)).differentiableAt.hasDerivAt
    have e:=D.conj_conj
    rw [conj_conj] at e
    exact e.differentiableAt.differentiableWithinAt
  have GA:=GD.analyticOnNhd isOpen_ball
  let t:ℂ:=(R/2:ℝ)
  have T:t∈ball (0:ℂ) R:=by
    dsimp [t]
    rw [mem_ball,dist_zero_right,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have Tp:0<t.re:=by simp [t];positivity
  have B:∀ᶠ z in 𝓝 t,z∈ball (0:ℂ) R∧0<z.re:=by
    filter_upwards [isOpen_ball.mem_nhds T,(continuous_re.tendsto t).eventually (Ioi_mem_nhds Tp)] with z Z H
    exact ⟨Z,H⟩
  have EF:F=ᶠ[𝓝 t]G:=by
    filter_upwards [B] with z ⟨Z,H⟩
    unfold G
    rw [C z Z H,conj_conj]
  have EQ:=FA.eqOn_of_preconnected_of_eventuallyEq GA (convex_ball (0:ℂ) R).isPreconnected T EF
  intro z Z
  have E:=EQ (Ref Z)
  simpa only [G,conj_conj] using E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
