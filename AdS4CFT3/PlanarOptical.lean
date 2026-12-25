import AdS4CFT3.PlanarTransportMetric
import AdS4CFT3.MaxwellAction
import Mathlib.Analysis.InnerProductSpace.Calculus
/-! # Exact optical conductivity of the neutral planar AdS₄ black brane
No horizon-to-boundary conservation of the conductivity is postulated.
In ingoing EF gauge the unique horizon-regular solution is constant in radius
for every retarded frequency, not merely to first order in frequency. -/
noncomputable section
namespace AdS4CFT3.Planar
open Real Complex Set Filter
open scoped Topology
def momentum(a:ℝ)(B:ℝ→ℂ)(u:ℝ):=(f a u:ℂ)*deriv B u
structure Ingoing(a:ℝ)(ω:ℂ)(B:ℝ→ℂ)(source tip:ℂ):Prop where
  diff:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ B u
  wave:∀u∈Ioo (0:ℝ) 1,HasDerivAt (momentum a B) (-2*I*ω*deriv B u) u
  boundary:Tendsto B (𝓝[>] 0) (𝓝 source)
  horizon:Tendsto B (𝓝[<] 1) (𝓝 tip)
  smoothflux:Tendsto (momentum a B) (𝓝[<] 1) (𝓝 0)
lemma right_end:∀ᶠ u:ℝ in 𝓝[<] 1,u∈Ioo (0:ℝ) 1:=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with u t s using ⟨s,t⟩
lemma left_end:∀ᶠ u:ℝ in 𝓝[>] 0,u∈Ioo (0:ℝ) 1:=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with u t s using ⟨t,s⟩
lemma integ{a:ℝ}{ω s t:ℂ}{B:ℝ→ℂ}(m:Ingoing a ω B s t){u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    momentum a B u+2*I*ω*B u=2*I*ω*t:=by
  let H:=fun x=>momentum a B x+2*I*ω*B x
  have D:∀u∈Ioo (0:ℝ) 1,HasDerivAt H 0 u:=by
    intro v hv;apply ((m.wave v hv).fun_add ((m.diff v hv).hasDerivAt.const_mul (2*I*ω))).congr_deriv;ring
  obtain ⟨c,h⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ hu=>(D _ hu).differentiableAt.differentiableWithinAt) (fun _ hu=>(D _ hu).deriv)
  have lim:Tendsto H (𝓝[<] 1) (𝓝 (2*I*ω*t)):=by simpa only [zero_add] using m.smoothflux.add (m.horizon.const_mul (2*I*ω))
  exact (h u hu).trans (tendsto_nhds_unique (f:=H) (tendsto_const_nhds.congr' (right_end.mono (fun v h' =>(h v h').symm))) lim)
lemma growth {w ω:ℂ}{F:ℝ}(p:0<F)(im:0≤ω.im):0≤2*inner ℝ w ((-2*I*ω*w)/(F:ℂ)):=by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  change 0≤2*((-2*I*ω*w/(F:ℂ))*starRingEnd ℂ w).re
  rw [show (-2*I*ω*w/(F:ℂ))*starRingEnd ℂ w=(-2*I*ω/(F:ℂ))*(w*starRingEnd ℂ w) by ring,Complex.mul_conj]
  norm_num [Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re]
  have n:=Complex.normSq_nonneg w;positivity
theorem unique{a:ℝ}(ha:a<3){ω s t:ℂ}(im:0≤ω.im){B:ℝ→ℂ}(m:Ingoing a ω B s t):
    s=t ∧ ∀u∈Ioo (0:ℝ) 1,B u=s:=by
  let W:=fun x:ℝ=>‖B x-t‖^2
  have mono:MonotoneOn W (Ioo (0:ℝ) 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo ..) (fun u hu=>((m.diff u hu).continuousAt.sub continuousAt_const).norm.pow 2 |>.continuousWithinAt)
    · intro u hu;exact ((m.diff u (interior_subset hu)).hasDerivAt.sub_const t).norm_sq.differentiableAt.differentiableWithinAt
    intro u hu;have h:u∈Ioo (0:ℝ) 1:=interior_subset hu
    have D:=((m.diff u h).hasDerivAt.sub_const t).norm_sq
    have ff:=positive ha h.1.le h.2;have z:(f a u:ℂ)≠0:=by exact_mod_cast ff.ne'
    have first:=integ m h;unfold momentum at first
    have eq:deriv B u=(-2*I*ω*(B u-t))/(f a u:ℂ):=by apply (eq_div_iff z).mpr;linear_combination (norm:=ring) first
    change 0≤deriv (fun x:ℝ=>‖B x-t‖^2) u
    rw [D.deriv,eq];exact growth ff im
  have vanish:Tendsto W (𝓝[<] 1) (𝓝 0):=by simpa [W] using (m.horizon.sub_const t).norm.pow 2
  have interior:∀u∈Ioo (0:ℝ) 1,B u=t:=by
    intro u hu;by_contra n
    have p:0<W u:=pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr n)) 2
    have gt:∀ᶠ v:ℝ in 𝓝[<] 1,u<v:=mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.2)
    obtain ⟨v,hv,hv',hvu⟩:=(right_end.and (gt.and (vanish (Iio_mem_nhds p)))).exists
    exact (not_lt_of_ge (mono hu hv hv'.le)) hvu
  have st:s=t:=tendsto_nhds_unique m.boundary (tendsto_const_nhds.congr' (left_end.mono (fun _ h=>(interior _ h).symm)))
  exact ⟨st,fun u h=>(interior u h).trans st.symm⟩
lemma constant(a:ℝ)(ω s:ℂ):Ingoing a ω (fun _=>s) s s:=by
  have z:momentum a (fun _=>s)=fun _=>0:=by funext t;simp [momentum]
  refine ⟨fun _ _=>differentiableAt_const _,?_,tendsto_const_nhds,tendsto_const_nhds,?_⟩
  · intro u _;rw [z];simp;exact hasDerivAt_const _ _
  · rw [z];exact tendsto_const_nhds
def current(g a:ℝ)(ω:ℂ)(B:ℝ→ℂ)(u:ℝ):= ((g:ℂ)^2)⁻¹*(momentum a B u+I*ω*B u)
def electric(ω s:ℂ):=I*ω*s
def sigma(g:ℝ):ℝ:=1/g^2
def CJ(g:ℝ):ℝ:=2/(π^2*g^2)
theorem Kubo{g:ℝ}(g0:g≠0){ω s t:ℂ}(w0:ω≠0)(s0:s≠0)(im:0≤ω.im){B:ℝ→ℂ}(m:Ingoing 0 ω B s t):
    Tendsto (fun u:ℝ=>current g 0 ω B u/electric ω s) (𝓝[>] 0) (𝓝 (sigma g:ℂ)) ∧
      sigma g=π^2*CJ g/2:=by
  obtain ⟨_,eq⟩:=unique (by norm_num) im m
  refine ⟨tendsto_const_nhds.congr' ?_,?_⟩
  · filter_upwards [left_end] with u hu
    have c:B=ᶠ[𝓝 u] (fun _=>s):=by filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv using eq v hv
    have d:deriv B u=0:=by rw [c.deriv_eq,deriv_const]
    rw [current,momentum,electric,d,eq u hu];unfold sigma
    push_cast;have g':(g:ℂ)≠0:=by exact_mod_cast g0
    field_simp [g',w0,s0,Complex.I_ne_zero] <;> ring
  · unfold sigma CJ;field_simp [g0,Real.pi_ne_zero]
end AdS4CFT3.Planar
