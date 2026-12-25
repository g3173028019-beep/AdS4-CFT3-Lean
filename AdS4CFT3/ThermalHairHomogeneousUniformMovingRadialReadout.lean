import AdS4CFT3.ThermalHairHomogeneousUniformRadialPrimitive
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Moving readout of an arbitrary real Banach-valued radial profile

Point evaluation in the sup-norm profile space is not
differentiable in operator norm as the coordinate moves.
The exact ordinary derivative follows directly by splitting
the difference quotient into the uniform profile variation
and the frozen-profile movement. This works for the actual
original real compact saddle profiles as well as the complex
physical master convention.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem moving_uniform_profile_evaluation
    {K:Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {Q:ℝ→C(K,E)} {Q1:C(K,E)} {x:ℝ→K} {t:ℝ} {v:E}
    (D:HasDerivAt Q Q1 t) (X:ContinuousAt x t)
    (H:HasDerivAt (fun s=>Q t (x s)) v t):
    HasDerivAt (fun s=>Q s (x s)) (Q1 (x t)+v) t:=by
  have Ev:Continuous (fun q:C(K,E)×K=>q.1 q.2):=continuous_eval
  have T:=Ev.continuousAt.tendsto.comp
    (D.tendsto_slope.prodMk_nhds (X.tendsto.mono_left (nhdsWithin_le_nhds (s:={t}ᶜ))))
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (T.add H.tendsto_slope).congr'
  filter_upwards with s
  change (slope Q t s) (x s)+slope (fun y=>Q t (x y)) t s=slope (fun y=>Q y (x y)) t s
  simp only [slope_def_module,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_sub]
  abel

theorem uniform_fixed_profile_readout_jet
    {l h t u:ℝ} (L:l≤h) {Q:ℝ→C(Icc l h,E)} {Q1:C(Icc l h,E)}
    (D:HasDerivAt Q Q1 t):
    HasDerivAt (fun s=>uniformRadialReadout L (Q s) u) (uniformRadialReadout L Q1 u) t:=by
  simpa only [uniformRadialReadout,Function.comp_def,ContinuousMap.evalCLM_apply] using
    (ContinuousMap.evalCLM ℝ (uniformRadialClamp L u):C(Icc l h,E)→L[ℝ] E).hasFDerivAt.comp_hasDerivAt t D

theorem uniform_moving_radial_readout_jet
    {l h t du:ℝ} {u:ℝ→ℝ} (L:l≤h)
    {Q:ℝ→C(Icc l h,E)} {Q1:C(Icc l h,E)}
    (D:HasDerivAt Q Q1 t) (U:HasDerivAt u du t)
    (F:DifferentiableAt ℝ (uniformRadialReadout L (Q t)) (u t)):
    HasDerivAt (fun s=>uniformRadialReadout L (Q s) (u s))
      (uniformRadialReadout L Q1 (u t)+du • deriv (uniformRadialReadout L (Q t)) (u t)) t:=by
  have C:ContinuousAt (fun s=>uniformRadialClamp L (u s)) t:=
    (uniformRadialClamp_continuous L).continuousAt.comp U.continuousAt
  exact moving_uniform_profile_evaluation D C (F.hasDerivAt.scomp t U)

#print axioms moving_uniform_profile_evaluation
#print axioms uniform_moving_radial_readout_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
