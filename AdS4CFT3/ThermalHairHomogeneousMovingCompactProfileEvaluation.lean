import AdS4CFT3.ThermalHairHomogeneousStaticBFProfileDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Genuine moving compact profile differentiation at fixed physical radius

When the physical horizon moves, the compact radial coordinate of
a fixed areal radius is parameter dependent. A Banach-differentiable
continuous compact profile Q(s), continuous coordinate x(s), and
the derivative of its frozen-profile spatial evaluation suffice:
  d[Q(s)(x(s))] = Q′(s)(x(s)) + d[Q(s₀)(x(s))].
Uniform norm convergence of the profile slope and continuous joint
evaluation prove this identity without falsely assuming operator
norm differentiability of point evaluation. It applies to complex
BF value, normal and finite renormalized energy profiles.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem moving_compact_profile_evaluation_jet
    {K:Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {Q:ℝ→C(K,ℂ)} {Q1:C(K,ℂ)} {x:ℝ→K} {t:ℝ} {v:ℂ}
    (D:HasDerivAt Q Q1 t) (X:ContinuousAt x t)
    (E:HasDerivAt (fun s=>Q t (x s)) v t):
    HasDerivAt (fun s=>Q s (x s)) (Q1 (x t)+v) t:=by
  have Ev:Continuous (fun q:C(K,ℂ)×K=>q.1 q.2):=continuous_eval
  have T:=Ev.continuousAt.tendsto.comp
    (D.tendsto_slope.prodMk_nhds (X.tendsto.mono_left (nhdsWithin_le_nhds (s:={t}ᶜ))))
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (T.add E.tendsto_slope).congr'
  filter_upwards with s
  change (slope Q t s) (x s)+slope (fun y=>Q t (x y)) t s=slope (fun y=>Q y (x y)) t s
  simp only [slope_def_module,ContinuousMap.smul_apply,ContinuousMap.sub_apply,Complex.real_smul]
  ring

theorem moving_compact_cutoff_profile_variation
    {K:Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {Q:ℝ→C(K,ℂ)} {Q1:C(K,ℂ)} {x:ℝ→ℝ→K} {t:ℝ} {uv:K}
    {E:ℝ→ℝ→ℂ} {move:ℝ→ℂ}
    (D:HasDerivAt Q Q1 t)
    (UV:Tendsto (x t) atTop (𝓝 uv))
    (MoveUV:Tendsto move atTop (𝓝 0))
    (X:∀ᶠ r in atTop,ContinuousAt (fun s=>x s r) t)
    (M:∀ᶠ r in atTop,HasDerivAt (fun s=>Q t (x s r)) (move r) t)
    (H:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,E s r=Q s (x s r)):
    HasDerivAt (fun s=>Q s uv) (Q1 uv) t∧
      Tendsto (E t) atTop (𝓝 (Q t uv))∧
      Tendsto (fun r=>deriv (fun s=>E s r) t) atTop (𝓝 (Q1 uv)):=by
  refine ⟨fixed_BF_profile_evaluation_jet D uv,?_,?_⟩
  · apply ((Q t).continuous.continuousAt.tendsto.comp UV).congr'
    filter_upwards [H] with r hr
    exact hr.self_of_nhds.symm
  · have L:=(Q1.continuous.continuousAt.tendsto.comp UV).add MoveUV
    rw [add_zero] at L
    apply L.congr'
    filter_upwards [X,M,H] with r xr mr hr
    exact ((moving_compact_profile_evaluation_jet D xr mr).congr_of_eventuallyEq hr).deriv.symm

#print axioms moving_compact_profile_evaluation_jet
#print axioms moving_compact_cutoff_profile_variation
end AdS4CFT3.Scalar.Thermal.Homogeneous
