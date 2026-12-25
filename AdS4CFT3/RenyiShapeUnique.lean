import AdS4CFT3.RenyiShapeRadial
/-! # Uniqueness of the normalized IR regular solution of the shape equation.
This uses a true conserved Wronskian. Without the horizon condition a
second, singular solution is not excluded merely by the UV normalization. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape
open Real Filter Set
open scoped Topology
structure RegularMode (H:ℝ)(y:ℝ→ℝ):Prop where
  diff:∀r,H<r→DifferentiableAt ℝ y r
  eqn:∀r,H<r→HasDerivAt (Flux H y) (r^2/G H r*y r) r
  ir:Tendsto y (𝓝[>] H) (𝓝 0)
  irFlux:Tendsto (Flux H y) (𝓝[>] H) (𝓝 0)
  uv:Tendsto y atTop (𝓝 1)
theorem physical {H:ℝ}(hH:1/2<H):RegularMode H (radial H) where
  diff:=fun _ hr=>(radialD hH hr).differentiableAt
  eqn:=fun _ hr=>shape_ODE hH hr
  ir:=vanishes hH
  irFlux:=flux_vanishes hH
  uv:=normalized hH
lemma const_on {F:ℝ→ℝ}{H:ℝ}(hd:∀r,H<r→HasDerivAt F 0 r):∃c,∀r,H<r→F r=c:=by
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr=>(hd r hr).differentiableAt.differentiableWithinAt) (fun r hr=>(hd r hr).deriv)
def diffFlux(H:ℝ)(y:ℝ→ℝ)(r:ℝ):=Flux H y r-(r+m H)*y r
theorem wronskian {H:ℝ}(hH:1/2<H){y:ℝ→ℝ}(dy:∀s,H<s→DifferentiableAt ℝ y s)(eqn:∀s,H<s→HasDerivAt (Flux H y) (s^2/G H s*y s) s){r:ℝ}(hr:H<r):
    HasDerivAt (fun s=>diffFlux H y s*radial H s) 0 r:=by
  have dv:=radialD hH hr
  have d:=((eqn _ hr).fun_sub (((hasDerivAt_id' r).add_const (m H)).fun_mul (dy _ hr).hasDerivAt))
  apply (d.fun_mul dv).congr_deriv
  have g:=(exteriorG hH hr).ne'
  have p:r≠0:=by linarith
  have e:r+m H=r^2*W (m H) r:=by unfold W;field_simp [p]
  have fact:G H r+r^2*(W (m H) r)^2=r^2:=factorizable (m H) (by linarith)
  change (r^2/G H r*y r-(1*y r+(r+m H)*deriv y r))*radial H r+diffFlux H y r*(W (m H) r/G H r*radial H r)=0
  unfold diffFlux Flux;rw [e];field_simp [g];linear_combination (norm:=ring_nf) -(y r)*(radial H r)*fact
theorem selected {H:ℝ}(hH:1/2<H){y:ℝ→ℝ}(h:RegularMode H y){r:ℝ}(hr:H<r):
    y r=radial H r:=by
  have a:Tendsto (fun t:ℝ=>t+m H) (𝓝[>] H) (𝓝 (H+m H)):=(continuousAt_id.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have hz:Tendsto (fun s=>diffFlux H y s*radial H s) (𝓝[>] H) (𝓝 0):=by
    simpa only [mul_zero,sub_zero,diffFlux] using (h.irFlux.sub (a.mul h.ir)).mul (vanishes hH)
  obtain ⟨c,ec⟩:=const_on (fun _ hr=>wronskian hH h.diff h.eqn hr)
  have E:(fun _=>c)=ᶠ[𝓝[>] H] (fun s=>diffFlux H y s*radial H s):=by filter_upwards [self_mem_nhdsWithin] with s hs using (ec s hs).symm
  have hc:c=0:=tendsto_nhds_unique (tendsto_const_nhds.congr' E) hz
  have ident(s:ℝ)(hs:H<s):diffFlux H y s=0:=by
    exact (mul_eq_zero.mp ((ec s hs).trans hc)).resolve_right (positive hH hs).ne'
  have hh(s:ℝ)(hs:H<s):HasDerivAt (fun t=>y t/radial H t) 0 s:=by
    apply ((h.diff _ hs).hasDerivAt.fun_div (radialD hH hs) (positive hH hs).ne').congr_deriv
    have ze:=ident s hs;unfold diffFlux Flux at ze
    have gs:=(exteriorG hH hs).ne';have sp:s≠0:=by linarith
    have zz:deriv y s=W (m H) s/G H s*y s:=by unfold W;field_simp [gs,sp];linear_combination ze
    rw [zz];ring
  obtain ⟨d,ed⟩:=const_on hh
  have hd:d=1:=by
    have lim:Tendsto (fun t=>y t/radial H t) atTop (𝓝 1):=by simpa only [div_one,Pi.div_def] using h.uv.div (normalized hH) (by norm_num:(1:ℝ)≠0)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop H).mono (fun s hs=>(ed s hs).symm))) lim
  exact (div_eq_one_iff_eq (positive hH hr).ne').mp ((ed r hr).trans hd)
end AdS4CFT3.Renyi.Shape
