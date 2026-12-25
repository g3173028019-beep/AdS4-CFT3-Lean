import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! # Joint dependence of normalized horizon seed fixed points

Analyticity of the physical two incoming columns at one
background does not establish their joint continuity as
the nonlinear background varies. In a common moving-tip
slab representation, a uniformly contractive affine
normal update has a continuous fixed point if its
operator and inhomogeneous term converge jointly.
The estimate only uses evaluation of the perturbed map
at the reference solution and is valid for general
parameter filters (background and frequency together).
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter
open scoped Topology

theorem joint_uniform_fixedpoint_tendsto
    {X E:Type*} [MetricSpace E] {F:Filter X}
    {u:X→E} {u0:E} {A:X→E→E} {q:NNReal}
    (hq:(q:ℝ)<1)
    (contract:∀ᶠ x in F,LipschitzWith q (A x))
    (fixed:∀ᶠ x in F,A x (u x)=u x)
    (base:Tendsto (fun x=>A x u0) F (𝓝 u0)):
    Tendsto u F (𝓝 u0):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have ep':0<ε*(1-(q:ℝ)):=mul_pos ep (sub_pos.mpr hq)
  have C:=Metric.tendsto_nhds.mp base (ε*(1-(q:ℝ))) ep'
  filter_upwards [contract,fixed,C] with x L U D
  have h:=dist_triangle (A x (u x)) (A x u0) u0
  have k:=L.dist_le_mul (u x) u0
  rw [U] at h k
  have bound:dist (u x) u0≤(q:ℝ)*dist (u x) u0+dist (A x u0) u0:=h.trans (add_le_add k le_rfl)
  apply (lt_of_mul_lt_mul_right ?_ (sub_nonneg.mpr hq.le))
  nlinarith only [bound,D]

theorem joint_affine_seed_fixedpoint_continuity
    {K X E:Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    {F:Filter X} {M:X→E→L[K]E} {M0:E→L[K]E}
    {c u:X→E} {c0 u0:E}
    (Mn:Tendsto M F (𝓝 M0)) (Cn:Tendsto c F (𝓝 c0))
    (small:‖M0‖<1)
    (fixed:∀ᶠ x in F,M x (u x)+c x=u x)
    (base:M0 u0+c0=u0):
    Tendsto u F (𝓝 u0):=by
  let q:NNReal:=⟨(‖M0‖+1)/2,by positivity⟩
  have hq:(q:ℝ)<1:=by change (‖M0‖+1)/2<1;linarith
  have q0:‖M0‖<(q:ℝ):=by change ‖M0‖<(‖M0‖+1)/2;linarith
  have near:∀ᶠ x in F,‖M x‖<(q:ℝ):=Mn.norm.eventually (Iio_mem_nhds q0)
  let A:=fun x v=>M x v+c x
  have H:∀ᶠ x in F,LipschitzWith q (A x):=by
    filter_upwards [near] with x hx
    apply LipschitzWith.of_dist_le_mul
    intro v w
    unfold A
    rw [dist_add_right,dist_eq_norm,dist_eq_norm,←map_sub]
    exact ((M x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))
  have U:Tendsto (fun x=>M x u0) F (𝓝 (M0 u0)):=
    ((ContinuousLinearMap.apply K E u0).continuous.continuousAt.tendsto).comp Mn
  have C:=U.add Cn
  rw [base] at C
  exact joint_uniform_fixedpoint_tendsto hq H fixed C

#print axioms joint_uniform_fixedpoint_tendsto
#print axioms joint_affine_seed_fixedpoint_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency

