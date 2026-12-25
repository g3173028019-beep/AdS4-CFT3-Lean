import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Strong BF pair parameter derivative from a genuine differentiable compact profile

For a fixed physical logarithm L(r), suppose the
nonlinear scalar BF value and normal are represented
by continuous compactified profiles:
   X(s,r)=α(s)L(r)+B(s,x(r)),
   L(r)(N(s,r)−α(s))=C(s,x(r)),
with x(r)→UV, β(s)=B(s,UV), C(s,UV)=0. If B,C
are differentiable as actual Banach-valued paths,
then their fixed-radius parameter derivatives have
the full strong BF trace (δα,δβ), including the
logarithmic normal remainder, by continuous
evaluation. No interchange of infinite limits and
pointwise differentiability is assumed, and no
rate beyond the continuous compact profile is
needed. This is the precise analytic condition
for identifying the static Jacobi source matrix
with derivatives of a genuine nonlinear BF chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

variable {K:Type*} [TopologicalSpace K] [CompactSpace K]

theorem fixed_BF_profile_evaluation_jet
    {B:ℝ→C(K,ℂ)} {t:ℝ} {B1:C(K,ℂ)} (D:HasDerivAt B B1 t) (x:K):
    HasDerivAt (fun s=>B s x) (B1 x) t:=by
  let E:C(K,ℂ)→L[ℝ] ℂ:=ContinuousMap.evalCLM ℝ x
  simpa only [Function.comp_def,E,ContinuousMap.evalCLM_apply] using E.hasFDerivAt.comp_hasDerivAt t D

theorem actual_BF_value_parameter_profile
    {t:ℝ} {L:ℝ→ℂ} {α:ℝ→ℂ} {α1:ℂ} {X:ℝ→ℝ→ℂ}
    {B:ℝ→C(K,ℂ)} {B1:C(K,ℂ)} {x:ℝ→K} {uv:K}
    (U:Tendsto x atTop (𝓝 uv)) (A:HasDerivAt α α1 t) (D:HasDerivAt B B1 t)
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,X s r=α s*L r+B s (x r)):
    Tendsto (fun r=>deriv (fun s=>X s r) t-α1*L r) atTop (𝓝 (B1 uv)):=by
  have T:=B1.continuous.continuousAt.tendsto.comp U
  apply T.congr'
  filter_upwards [E] with r er
  have H:=((A.mul_const (L r)).fun_add (fixed_BF_profile_evaluation_jet D (x r))).congr_of_eventuallyEq er
  change B1 (x r)=deriv (fun s=>X s r) t-α1*L r
  rw [H.deriv]
  ring

theorem actual_BF_normal_parameter_profile
    {t:ℝ} {L:ℝ→ℂ} {α:ℝ→ℂ} {α1:ℂ} {N:ℝ→ℝ→ℂ}
    {C:ℝ→C(K,ℂ)} {C1:C(K,ℂ)} {x:ℝ→K} {uv:K}
    (U:Tendsto x atTop (𝓝 uv)) (A:HasDerivAt α α1 t) (D:HasDerivAt C C1 t)
    (zero:∀ᶠ s in 𝓝 t,C s uv=0)
    (ne:∀ᶠ r in atTop,L r≠0)
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,L r*(N s r-α s)=C s (x r)):
    Tendsto (fun r=>L r*(deriv (fun s=>N s r) t-α1)) atTop (𝓝 0):=by
  have c0: C1 uv=0:=
    (fixed_BF_profile_evaluation_jet D uv).unique ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq zero)
  have T:=C1.continuous.continuousAt.tendsto.comp U
  rw [c0] at T
  apply T.congr'
  filter_upwards [ne,E] with r rn er
  have eq:(fun s=>N s r)=ᶠ[𝓝 t](fun s=>α s+C s (x r)/L r):=by
    filter_upwards [er] with s q
    have e:N s r-α s=C s (x r)/L r:=(eq_div_iff rn).mpr (by linear_combination q)
    linear_combination e
  have H:=(A.fun_add ((fixed_BF_profile_evaluation_jet D (x r)).div_const (L r))).congr_of_eventuallyEq eq
  change C1 (x r)=L r*(deriv (fun s=>N s r) t-α1)
  rw [H.deriv]
  field_simp [rn] <;> ring

theorem actual_strong_BF_parameter_pair
    {t:ℝ} {L:ℝ→ℂ} {α:ℝ→ℂ} {α1:ℂ} {X N:ℝ→ℝ→ℂ}
    {B C:ℝ→C(K,ℂ)} {B1 C1:C(K,ℂ)} {x:ℝ→K} {uv:K}
    (U:Tendsto x atTop (𝓝 uv)) (A:HasDerivAt α α1 t)
    (Db:HasDerivAt B B1 t) (Dc:HasDerivAt C C1 t)
    (zero:∀ᶠ s in 𝓝 t,C s uv=0)
    (ne:∀ᶠ r in atTop,L r≠0)
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,X s r=α s*L r+B s (x r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,L r*(N s r-α s)=C s (x r)):
    HasDerivAt (fun s=>B s uv) (B1 uv) t∧
      Tendsto (fun r=>deriv (fun s=>X s r) t-α1*L r) atTop (𝓝 (B1 uv))∧
      Tendsto (fun r=>L r*(deriv (fun s=>N s r) t-α1)) atTop (𝓝 0):=
  ⟨fixed_BF_profile_evaluation_jet Db uv,actual_BF_value_parameter_profile U A Db Xeq,
    actual_BF_normal_parameter_profile U A Dc zero ne Neq⟩

#print axioms actual_strong_BF_parameter_pair
end AdS4CFT3.Scalar.Thermal.Homogeneous
