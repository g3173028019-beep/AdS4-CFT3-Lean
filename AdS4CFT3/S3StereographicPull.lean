import AdS4CFT3.S3RadialHomotopy
import AdS4CFT3.S3CoulombSaddle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-! # Chartwise primitives of a tangent-closed form on the true quaternion S³
We pull an ambient one-form to genuine smooth stereographic charts. Curvature
commutes with pullback by symmetry of the second Fréchet derivative. -/
noncomputable section
namespace AdS4CFT3.OneLoop.SphereGauge
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.BPS AdS4CFT3.OneLoop.RadialGauge
open Set Filter Metric
open scoped Quaternion InnerProductSpace ContDiff Topology
variable {X Y F:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def pull (A:Form Y F)(g:X→Y)(x:X):X→L[ℝ]F:=(A (g x)).comp (fderiv ℝ g x)
theorem smooth_pull {A:Form Y F}{g:X→Y}(hA:ContDiff ℝ ∞ A)(hg:ContDiff ℝ ∞ g):
    ContDiff ℝ ∞ (pull A g):=(hA.comp hg).clm_comp (hg.fderiv_right (by simp))
private theorem eval_fderiv {Z:Type*} [NormedAddCommGroup Z][NormedSpace ℝ Z]
    {a:X→Y→L[ℝ]Z}{x:X}(ha:DifferentiableAt ℝ a x)(v:X)(w:Y):
    fderiv ℝ (fun y=>a y w) x v=fderiv ℝ a x v w:=by
  have h:=(ContinuousLinearMap.apply ℝ Z w).hasFDerivAt.comp x ha.hasFDerivAt
  exact congrArg (fun L:X→L[ℝ]Z=>L v) h.fderiv
private theorem pull_diff {A:Form Y F}{g:X→Y}(hA:ContDiff ℝ ∞ A)(hg:ContDiff ℝ ∞ g)(x v w:X):
    (fderiv ℝ (pull A g) x v) w=
    A (g x) (fderiv ℝ (fderiv ℝ g) x v w)+ (fderiv ℝ A (g x) (fderiv ℝ g x v)) (fderiv ℝ g x w) := by
  rw [←eval_fderiv ((smooth_pull hA hg).differentiable (by simp) x) v w]
  have dg:ContDiff ℝ ∞ (fderiv ℝ g):=hg.fderiv_right (by simp)
  have h1:=((hA.differentiable (by simp) (g x)).hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt)
  have h2:=(ContinuousLinearMap.apply ℝ Y w).hasFDerivAt.comp x (dg.differentiable (by simp) x).hasFDerivAt
  have h:=(h1.clm_apply h2).fderiv
  exact congrArg (fun L:X→L[ℝ]F=>L v) h
theorem extD_pull {A:Form Y F}{g:X→Y}(hA:ContDiff ℝ ∞ A)(hg:ContDiff ℝ ∞ g)(x v w:X):
    extD (pull A g) x v w=extD A (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  unfold extD
  rw [pull_diff hA hg,pull_diff hA hg,hg.contDiffAt.isSymmSndFDerivAt (by simp) v w]
  abel
/-- The differential of a smooth sphere-valued map is tangent, including
maps into S³ with a parameter space other than a one-dimensional curve. -/
theorem unit_tangent {g:X→H}{x:X}(hg:DifferentiableAt ℝ g x)(hu:∀y,‖g y‖=1)(v:X):
    inner ℝ (g x) (fderiv ℝ g x v)=0 := by
  have he:(fun y=>‖g y‖^2)=fun _:X=>(1:ℝ):=funext (fun y=>by rw [hu y,one_pow])
  have h:=hg.hasFDerivAt.norm_sq.fderiv
  rw [he,(hasFDerivAt_const (𝕜:=ℝ) (c:=(1:ℝ)) (x:=x)).fderiv] at h
  have hv:=congrArg (fun L:X→L[ℝ]ℝ=>L v) h
  rw [two_smul] at hv
  change 0=inner ℝ (g x) (fderiv ℝ g x v)+inner ℝ (g x) (fderiv ℝ g x v) at hv
  linarith
abbrev Plane (p:H):= (ℝ ∙ p)ᗮ
def inv (p:H)(x:Plane p):H:=stereoInvFunAux p x
theorem inv_smooth (p:H):ContDiff ℝ ∞ (inv p):=contDiff_stereoInvFunAux.comp (Plane p).subtypeL.contDiff
theorem inv_unit {p:H}(hp:‖p‖=1)(x:Plane p):‖inv p x‖=1 :=
  mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hp x.property)
def ClosedOnSphere (A:Form H ℝ):Prop:=∀(q v w:H),‖q‖=1→inner ℝ q v=0→inner ℝ q w=0→extD A q v w=0
def potential (p:H)(A:Form H ℝ)(q:H):ℝ:=primitive (pull A (inv p)) (stereoToFun p q)
theorem stereographic_closed {A:Form H ℝ}(hA:ContDiff ℝ ∞ A)(hc:ClosedOnSphere A){p:H}(hp:‖p‖=1):
    ∀x v w,extD (pull A (inv p)) x v w=0 := by
  intro x v w
  rw [extD_pull hA (inv_smooth p)]
  exact hc _ _ _ (inv_unit hp x) (unit_tangent ((inv_smooth p).differentiable (by simp) x) (inv_unit hp) v)
    (unit_tangent ((inv_smooth p).differentiable (by simp) x) (inv_unit hp) w)
theorem chart_primitive {A:Form H ℝ}(hA:ContDiff ℝ ∞ A)(hc:ClosedOnSphere A){p:H}(hp:‖p‖=1)(x:Plane p):
    fderiv ℝ (primitive (pull A (inv p))) x=pull A (inv p) x :=
  abelian_primitive ((smooth_pull hA (inv_smooth p)).of_le (by simp)) (stereographic_closed hA hc hp) x
theorem stereo_smooth_at {p q:H}(hp:‖p‖=1)(hq:‖q‖=1)(hne:q≠p):
    ContDiffAt ℝ ∞ (stereoToFun p) q := by
  have hh:innerSL ℝ p q≠1:=by
    intro h
    let u:Metric.sphere (0:H) 1:=⟨p,mem_sphere_zero_iff_norm.mpr hp⟩
    let v:Metric.sphere (0:H) 1:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    exact hne (congrArg Subtype.val ((sphere_ext_iff u v).mpr h)).symm
  exact (contDiffOn_stereoToFun (v:=p)).contDiffAt (IsOpen.mem_nhds (isOpen_ne_fun (innerSL ℝ p).continuous continuous_const) hh)
theorem potential_smooth {A:Form H ℝ}(hA:ContDiff ℝ ∞ A){p q:H}(hp:‖p‖=1)(hq:‖q‖=1)(hne:q≠p):
    ContDiffAt ℝ ∞ (potential p A) q:=
  (smooth_primitive (smooth_pull hA (inv_smooth p))).contDiffAt.comp q (stereo_smooth_at hp hq hne)
/-- Derivative of the chart potential along any differentiable sphere-valued
family, not only along a specific set of frames or along polynomial test curves. -/
theorem chart_on_family {A:Form H ℝ}(hA:ContDiff ℝ ∞ A)(hc:ClosedOnSphere A){p:H}(hp:‖p‖=1)
    {g:X→H}{x:X}(hg:DifferentiableAt ℝ g x)(hu:∀y,‖g y‖=1)(hne:g x≠p):
    fderiv ℝ (potential p A ∘ g) x=(A (g x)).comp (fderiv ℝ g x) := by
  let k:=stereoToFun p ∘ g
  have hs:=(stereo_smooth_at hp (hu x) hne).differentiableAt (by simp)
  have hk:DifferentiableAt ℝ k x:=hs.comp x hg
  have hpg:DifferentiableAt ℝ (primitive (pull A (inv p))) (k x):=
    (smooth_primitive (smooth_pull hA (inv_smooth p))).differentiable (by simp) _
  have he: (inv p ∘ k)=ᶠ[𝓝 x] g := by
    filter_upwards [hg.continuousAt.eventually_ne hne] with y hy
    let q:Metric.sphere (0:H) 1:=⟨g y,mem_sphere_zero_iff_norm.mpr (hu y)⟩
    exact congrArg Subtype.val (stereo_left_inv hp (x:=q) hy)
  have hi:=he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x ((inv_smooth p).differentiable (by simp) _) hk] at hi
  change fderiv ℝ (primitive (pull A (inv p)) ∘ k) x=_
  rw [fderiv_comp x hpg hk,chart_primitive hA hc hp]
  unfold pull
  have hiq:inv p (k x)=g x:=he.eq_of_nhds
  rw [hiq,ContinuousLinearMap.comp_assoc,hi]
#print axioms extD_pull
#print axioms chart_primitive
#print axioms chart_on_family
end AdS4CFT3.OneLoop.SphereGauge
