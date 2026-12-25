import AdS4CFT3.PlanarCyclotronWindow
import AdS4CFT3.PlanarDyonicTransport
/-! # Resolved retarded longitudinal and Hall conductivities in the cyclotron window -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon.Cyclotron
open Complex Filter Set
open scoped Topology
def SX{a:ℝ}(ha:0≤a)(ht:a<3)(l w:ℝ):=xx (co l) (si l) (opt ha ht w)
def SY{a:ℝ}(ha:0≤a)(ht:a<3)(l w:ℝ):=xy (co l) (si l) (opt ha ht w)
lemma electric{a:ℝ}(ha:0≤a)(ht:a<3)(w:ℝ):opt ha ht w=Fr (DC.b a) (DC.absorb ha ht) w:=by
  simp only [opt,DC.optical,Fr,Complex.ofReal_one,one_pow,inv_one,one_mul]
lemma phys_channels {a t0:ℝ}(ha:0<a)(ht:a<3){t:ℝ→ℝ}(tt:Tendsto t (𝓝[≠] 0) (𝓝 t0)):
    ∀ᶠ l:ℝ in 𝓝[≠] 0,let w:=W (DC.b a) t l
                        let S:=opt ha.le ht w
                        (w≠0 ∧ abs w<DC.radius a ∧ de (co l) (si l) S≠0) ∧
                        SX ha.le ht l w-I*SY ha.le ht l w=hm l S ∧ SX ha.le ht l w+I*SY ha.le ht l w=hp l S:=by
  have bp:0<DC.b a:=by unfold DC.b;positivity
  have hq:0<(DC.h a)^2:=sq_pos_of_pos (DC.hp ha.le ht)
  have A:Tendsto (DC.absorb ha.le ht) (𝓝 0) (𝓝 (((DC.h a)^2:ℝ):ℂ)):=by simpa only [Complex.ofReal_pow] using DC.regular_limit ha.le ht
  have wl:=freq_limit (b:=DC.b a) tt
  have wa:=continuous_abs.continuousAt.tendsto.comp wl;rw [abs_zero] at wa
  filter_upwards [fractions_ev bp hq A tt,wa.eventually_lt_const (DC.radius_pos ha.le ht)] with l e s
  have cc:(co l:ℂ)≠0:=by exact_mod_cast (cp l).ne'
  have cs:(co l:ℂ)^2+(si l:ℂ)^2=1:=by exact_mod_cast unit l
  have sl:(si l:ℂ)=(l:ℂ)*(co l:ℂ):=by unfold si;push_cast;rfl
  have v:=channels cs cc sl e.1.2.1 e.1.2.2
  simp only [SX,SY,electric];exact ⟨⟨e.1.1,s,v.1⟩,v.2⟩
/-- Any detuning path with the same limiting displacement gives the same
two real-axis response eigenvalues. -/
theorem matrix_limit {a t0:ℝ}(ha:0<a)(ht:a<3){t:ℝ→ℝ}(tt:Tendsto t (𝓝[≠] 0) (𝓝 t0)):
    let b:ℂ:=DC.b a;let H:ℂ:=(DC.h a:ℂ)^2
    Tendsto (fun l:ℝ=>(l:ℂ)^2*SX ha.le ht l (W (DC.b a) t l)) (𝓝[≠] 0) (𝓝 (I*b/(2*(t0+I*b*H)))) ∧
    Tendsto (fun l:ℝ=>(l:ℂ)^2*SY ha.le ht l (W (DC.b a) t l)) (𝓝[≠] 0) (𝓝 (-b/(2*(t0+I*b*H)))):=by
  let b:ℂ:=DC.b a;let H:ℂ:=(DC.h a:ℂ)^2
  let d:ℂ:=(t0:ℂ)+I*b*H
  have bp:0<DC.b a:=by unfold DC.b;positivity
  have hq:0<(DC.h a)^2:=sq_pos_of_pos (DC.hp ha.le ht)
  have A:Tendsto (DC.absorb ha.le ht) (𝓝 0) (𝓝 (((DC.h a)^2:ℝ):ℂ)):=by simpa only [Complex.ofReal_pow] using DC.regular_limit ha.le ht
  obtain ⟨m,p⟩:=helicity_limit bp hq A tt
  have den:d≠0:=by simpa only [d,H,b,Complex.ofReal_pow] using detuning_nonzero bp hq t0
  rw [Complex.ofReal_pow] at m
  change Tendsto _ _ (𝓝 (I*b/d)) at m
  have x:=(m.add p).div_const (2:ℂ);rw [add_zero,div_div] at x
  have y:=(p.sub m).div_const (2*I);rw [zero_sub] at y
  have ex:I*b/(d*2)=I*b/(2*d):=by ring
  have ey:-(I*b/d)/(2*I)= -b/(2*d):=by field_simp [den,I_ne_zero] <;> ring
  rw [ex] at x;rw [ey] at y
  constructor
  · apply x.congr';filter_upwards [phys_channels ha ht tt] with l e
    rw [←electric,←e.2.1,←e.2.2];ring
  · apply y.congr';filter_upwards [phys_channels ha ht tt] with l e
    rw [←electric,←e.2.1,←e.2.2];field_simp [I_ne_zero] <;> ring
lemma lorentz_exact(b H t:ℝ):(I*(b:ℂ)/(2*((t:ℂ)+I*b*H))).re=b^2*H/(2*(t^2+b^2*H^2)):=by
  simp [Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring_nf
  rw [show b^2*H^2*4+t^2*4=2*(b^2*H^2*2+t^2*2) by ring,mul_inv_rev];ring
theorem leading_absorption {a t0:ℝ}(ha:0<a)(ht:a<3){t:ℝ→ℝ}(tt:Tendsto t (𝓝[≠] 0) (𝓝 t0)):
    let b:=DC.b a;let H:=(DC.h a)^2
    Tendsto (fun l:ℝ=>l^2*(SX ha.le ht l (W b t l)).re) (𝓝[≠] 0) (𝓝 (b^2*H/(2*(t0^2+b^2*H^2)))):=by
  have r:=Complex.continuous_re.continuousAt.tendsto.comp (matrix_limit ha ht tt).1
  have e:=lorentz_exact (DC.b a) ((DC.h a)^2) t0
  push_cast at e
  change Tendsto _ _ (𝓝 (I*(DC.b a:ℂ)/(2*((t0:ℂ)+I*DC.b a*(DC.h a:ℂ)^2))).re) at r
  rw [e] at r
  apply r.congr;intro l
  change (((l:ℂ)^2)*_).re=_
  rw [show (l:ℂ)^2=(((l^2:ℝ)):ℂ) by push_cast;rfl,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
end AdS4CFT3.Planar.Dyon.Cyclotron
