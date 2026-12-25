import AdS4CFT3.PlanarCyclotronHelicity
import AdS4CFT3.PlanarDyonicDC
/-! # A resolved cyclotron window with drifting detuning
Real ω=λb+λ²t(λ), t(λ)→t₀, λ=tan θ. A theorem on the real frequency axis
does not presume a meromorphic continuation or a quasinormal eigenvalue. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon.Cyclotron
open Complex Filter Set
open scoped Topology
def W(b:ℝ)(t:ℝ→ℝ)(l:ℝ):ℝ:=freq b (t l) l
def Fr(b:ℝ)(A:ℝ→ℂ)(w:ℝ):=I*(b:ℂ)/(w:ℂ)+A w
def DL(b:ℝ)(t:ℝ→ℝ)(l:ℝ):ℂ:=dlt b (t l) l
def QL(b:ℝ)(t:ℝ→ℝ)(A:ℝ→ℂ)(l:ℝ):ℂ:=Q b (t l) l (A (W b t l))
def ML(b:ℝ)(t:ℝ→ℝ)(A:ℝ→ℂ)(l:ℝ):ℂ:=Dm b (t l) l (A (W b t l))
def PL(b:ℝ)(t:ℝ→ℝ)(A:ℝ→ℂ)(l:ℝ):ℂ:=Dp b (t l) l (A (W b t l))
lemma wcast(b:ℝ)(t:ℝ→ℝ)(l:ℝ):(W b t l:ℂ)=(l:ℂ)*DL b t l:=by unfold W freq DL dlt;push_cast;ring
lemma freq_limit{b t0:ℝ}{t:ℝ→ℝ}(tt:Tendsto t (𝓝[≠] 0) (𝓝 t0)):Tendsto (W b t) (𝓝[≠] 0) (𝓝 0):=by
  have l:Tendsto (fun x:ℝ=>x) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  unfold W freq;simpa only [zero_mul,add_zero,mul_zero] using l.mul ((l.mul tt).const_add b)
lemma detuning_nonzero {b H:ℝ}(bp:0<b)(hp:0<H)(t:ℝ):(t:ℂ)+I*b*H≠0:=by
  intro e;have h:=congrArg Complex.im e
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,I_re,I_im,Complex.ofReal_re,mul_zero,one_mul,zero_add,add_zero,Complex.zero_im] at h
  exact (mul_pos bp hp).ne' h
structure Limits (b H t0:ℝ)(t:ℝ→ℝ)(A:ℝ→ℂ):Prop where
  d:Tendsto (DL b t) (𝓝[≠] 0) (𝓝 (b:ℂ))
  q:Tendsto (QL b t A) (𝓝[≠] 0) (𝓝 (I*(b:ℂ)))
  m:Tendsto (ML b t A) (𝓝[≠] 0) (𝓝 ((t0:ℂ)+I*b*H))
  p:Tendsto (PL b t A) (𝓝[≠] 0) (𝓝 (2*(b:ℂ)))
lemma component_limits{b H t0:ℝ}{A:ℝ→ℂ}(al:Tendsto A (𝓝 0) (𝓝 (H:ℂ))){t:ℝ→ℝ}(tt:Tendsto t (𝓝[≠] 0) (𝓝 t0)):Limits b H t0 t A:=by
  have at0:=al.comp (freq_limit (b:=b) tt)
  have T:Tendsto (fun l:ℝ=>(t l:ℂ)) (𝓝[≠] 0) (𝓝 (t0:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp tt
  have D:Tendsto (DL b t) (𝓝[≠] 0) (𝓝 (b:ℂ)):=by unfold DL dlt;simpa only [zero_mul,add_zero] using (frequency0.mul T).const_add (b:ℂ)
  refine ⟨D,?_,?_,?_⟩
  · unfold QL Q;simpa only [DL,Function.comp_def,zero_mul,add_zero] using ((frequency0.mul D).mul at0).const_add (I*(b:ℂ))
  · unfold ML Dm;exact T.add ((D.const_mul I).mul at0)
  · unfold PL Dp;simpa only [DL,Function.comp_def,zero_mul,add_zero] using (frequency0.mul (T.sub ((D.const_mul I).mul at0))).const_add (2*(b:ℂ))
def admissible(b:ℝ)(A:ℝ→ℂ)(t:ℝ→ℝ)(l:ℝ):Prop:=
  W b t l≠0 ∧ 1+I*(l:ℂ)*Fr b A (W b t l)≠0 ∧ 1-I*(l:ℂ)*Fr b A (W b t l)≠0
lemma fractions_ev {b H t0:ℝ}(bp:0<b)(hpos:0<H){A:ℝ→ℂ}(al:Tendsto A (𝓝 0) (𝓝 (H:ℂ))){t:ℝ→ℝ}(tt:Tendsto t (𝓝[≠] 0) (𝓝 t0)):
    ∀ᶠ l:ℝ in 𝓝[≠] 0,admissible b A t l ∧
      (l:ℂ)^2*hm l (Fr b A (W b t l))=(QL b t A l+I*l*(W b t l:ℂ))/ML b t A l ∧
      (l:ℂ)^2*hp l (Fr b A (W b t l))=(l:ℂ)*(QL b t A l-I*l*(W b t l:ℂ))/PL b t A l:=by
  have L:=component_limits (b:=b) al tt
  have bn:(b:ℂ)≠0:=by exact_mod_cast bp.ne'
  filter_upwards [self_mem_nhdsWithin,L.d.eventually_ne bn,L.m.eventually_ne (detuning_nonzero bp hpos t0),
    L.p.eventually_ne (mul_ne_zero (by norm_num) bn)] with l lp d m p
  have ln:(l:ℂ)≠0:=by exact_mod_cast (show l≠0 from lp)
  have e:=rescale (b:=(b:ℂ)) (t:=(t l:ℂ)) (l:=(l:ℂ)) (A:=A (W b t l)) ln d m p
  have w:(W b t l:ℂ)≠0:=by rw [wcast];exact mul_ne_zero ln d
  dsimp only at e
  have eq:(l:ℂ)*dlt b (t l) l=(W b t l:ℂ):=(wcast b t l).symm
  rw [eq] at e
  exact ⟨⟨by exact_mod_cast w,e.1.1,e.1.2⟩,e.2.1,e.2.2⟩
/-- The entire resonant circular polarization survives; the opposite one vanishes
at the same scaling. Real detuning can approach its target by any path. -/
theorem helicity_limit {b H t0:ℝ}(bp:0<b)(hpos:0<H){A:ℝ→ℂ}(al:Tendsto A (𝓝 0) (𝓝 (H:ℂ))){t:ℝ→ℝ}(tt:Tendsto t (𝓝[≠] 0) (𝓝 t0)):
    Tendsto (fun l:ℝ=>(l:ℂ)^2*hm l (Fr b A (W b t l))) (𝓝[≠] 0) (𝓝 (I*b/((t0:ℂ)+I*b*H))) ∧
    Tendsto (fun l:ℝ=>(l:ℂ)^2*hp l (Fr b A (W b t l))) (𝓝[≠] 0) (𝓝 0):=by
  have L:=component_limits (b:=b) al tt
  have w:Tendsto (fun l:ℝ=>(W b t l:ℂ)) (𝓝[≠] 0) (𝓝 0):=by simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp (freq_limit (b:=b) tt)
  have m:= (L.q.add ((frequency0.const_mul I).mul w)).div L.m (detuning_nonzero bp hpos t0)
  have p:=(frequency0.mul (L.q.sub ((frequency0.const_mul I).mul w))).div L.p (mul_ne_zero (by norm_num) (by exact_mod_cast bp.ne'))
  simp only [mul_zero,add_zero,zero_mul,zero_div] at m p
  exact ⟨m.congr' ((fractions_ev bp hpos al tt).mono (fun _ e=>e.2.1.symm)),p.congr' ((fractions_ev bp hpos al tt).mono (fun _ e=>e.2.2.symm))⟩
end AdS4CFT3.Planar.Dyon.Cyclotron
