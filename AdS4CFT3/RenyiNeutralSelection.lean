import AdS4CFT3.RenyiNeutralExistence
/-! # Unique ordinary replica saddle response
An affine combination of two normalized field-equation solutions is again
a normalized solution for *any real coefficient*. The maximum principle
thus selects one solution without any independent horizon derivative data. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.General
open Real Filter Set
open scoped Topology
def mix(y z:ℝ→ℝ)(a t:ℝ):=y t+a*(z t-y t)
lemma affine {H M Q:ℝ}{y z:ℝ→ℝ}(m:Dirichlet H M Q y)(n:Dirichlet H M Q z)(a:ℝ):Dirichlet H M Q (mix y z a):=by
  have d(t:ℝ)(ht:H<t):HasDerivAt (mix y z a) (deriv y t+a*(deriv z t-deriv y t)) t:=
    (m.d t ht).hasDerivAt.fun_add (((n.d t ht).hasDerivAt.fun_sub (m.d t ht).hasDerivAt).const_mul a)
  refine ⟨fun t ht=>(d t ht).differentiableAt,?_,?_,?_⟩
  · intro t ht
    apply (((m.eqn t ht).fun_add (((n.eqn t ht).fun_sub (m.eqn t ht)).const_mul a)).congr_of_eventuallyEq ?_).congr_deriv
    · unfold mix;ring
    · filter_upwards [Ioi_mem_nhds ht] with s hs;unfold flux;rw [(d s hs).deriv];ring
  · change Tendsto (fun t=>y t+a*(z t-y t)) _ _
    simpa only [sub_self,mul_zero,add_zero] using m.ir.add ((n.ir.sub m.ir).const_mul a)
  · change Tendsto (fun t=>y t+a*(z t-y t)) _ _
    simpa only [sub_self,mul_zero,add_zero] using m.uv.add ((n.uv.sub m.uv).const_mul a)
theorem unique {H M Q:ℝ}{y z:ℝ→ℝ}(h:0<H)(e:∀r,H<r→0<f M Q r)(m:Dirichlet H M Q y)(n:Dirichlet H M Q z)
    {r:ℝ}(hr:H<r):y r=z r:=by
  by_contra ne
  have nz:z r-y r≠0:=sub_ne_zero.mpr (fun eq=>ne eq.symm)
  have a:=nonnegative h e (affine m n (-(y r+1)/(z r-y r))) hr
  unfold mix at a;rw [div_mul_cancel₀ _ nz] at a;linarith
end AdS4CFT3.Renyi.Shape.General
namespace AdS4CFT3.Renyi.Shape.Neutral
open General Real Filter Set
open scoped Topology
/-- A unique normalizable coefficient of an existing boundary-value solution,
with strict departure from the BPS proportionality for every non-vacuum q. -/
theorem selected {q L G:ℝ}(hq:0<q)(h1:q≠1)(hL:L≠0)(hG:0<G):
    ∃!β:ℝ,(∃y:ℝ→ℝ,Dirichlet (Ordinary.root q) (Ordinary.mass (Ordinary.root q)) 0 y ∧
      UVcoefficient y β) ∧ 12*Twist.neutral q L G/π<FGgeneral q L G (Ordinary.mass (Ordinary.root q)) β:=by
  obtain ⟨β,uv,lt⟩:=all_replica hq h1 hL hG
  refine ⟨β,⟨⟨mode q hq,physical hq,uv⟩,lt⟩,?_⟩
  rintro b ⟨⟨y,dy,uy⟩,_⟩
  apply tendsto_nhds_unique uy
  apply uv.congr'
  filter_upwards [eventually_gt_atTop (Ordinary.root q)] with r hr
  rw [unique (Ordinary.root_pos hq) (neutral_exterior hq).outside dy (physical hq) hr]
end AdS4CFT3.Renyi.Shape.Neutral
