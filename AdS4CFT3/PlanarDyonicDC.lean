import AdS4CFT3.PlanarDyonicAsymptotic
import AdS4CFT3.PlanarDyonicKubo
import AdS4CFT3.PlanarRNThermo
/-! # Hall drift and the first dissipative term at nonzero magnetic field
This is the homogeneous clean state at fixed B≠0, finite nonextremal density
scale; it is not a weak-field cyclotron-pole approximation. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon
open Complex Filter Set
open scoped Topology
lemma frequency0:Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝[≠] 0) (𝓝 (0:ℂ)):=by
  simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ)))
lemma regular_dc {X Y:ℝ→ℂ}{p k h L:ℂ}
    (x:Tendsto (fun t:ℝ=>(X t+p*t)/(t:ℂ)^2) (𝓝[≠] 0) (𝓝 L))
    (y:Tendsto (fun t:ℝ=>(Y t-k)/(t:ℂ)^2) (𝓝[≠] 0) (𝓝 h)):
    Tendsto X (𝓝[≠] 0) (𝓝 0) ∧ Tendsto Y (𝓝[≠] 0) (𝓝 k) ∧ Tendsto (fun t:ℝ=>X t/t) (𝓝[≠] 0) (𝓝 (-p)):=by
  have nz:∀ᶠ t:ℝ in 𝓝[≠] 0,(t:ℂ)≠0:=by
    filter_upwards [self_mem_nhdsWithin] with t h;exact_mod_cast (show t≠0 from h)
  have l:=(x.mul (frequency0.pow 2)).sub (frequency0.const_mul p);simp only [zero_pow (by decide:2≠0),mul_zero,sub_zero] at l
  have q:=(y.mul (frequency0.pow 2)).add_const k;simp only [zero_pow (by decide:2≠0),mul_zero,zero_add] at q
  have r:=(x.mul frequency0).sub_const p;simp only [mul_zero,zero_sub] at r
  refine ⟨l.congr' ?_,q.congr' ?_,r.congr' ?_⟩ <;> filter_upwards [nz] with t nt
  all_goals field_simp [nt] <;> ring
def Bfield(s μ:ℝ):=s*μ
def charge(c μ g:ℝ):=c*μ/g^2
def enthalpy(a g:ℝ):=DC.enthalpy a/g^2
/-- At fixed B, the exact DC Hall ratio and linear imaginary coefficient are
respectively charge/B and (ε+p)/B². -/
theorem hall_drift {a μ g c s:ℝ}(ha:0<a)(ht:a<3)(mu:μ^2=4*a)(cs:c^2+s^2=1)(sn:s≠0)(gn:g≠0):
    let S:=opt ha.le ht
    Tendsto (fun t:ℝ=>xx c s (S t)/(g:ℂ)^2) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun t:ℝ=>xy c s (S t)/(g:ℂ)^2) (𝓝[≠] 0) (𝓝 ((charge c μ g/Bfield s μ:ℝ):ℂ)) ∧
    Tendsto (fun t:ℝ=>xx c s (S t)/(g:ℂ)^2/(t:ℂ)) (𝓝[≠] 0) (𝓝 (-I*((enthalpy a g/(Bfield s μ)^2:ℝ):ℂ))) :=by
  have csc:(c:ℂ)^2+(s:ℂ)^2=1:=by exact_mod_cast cs
  have sc:(s:ℂ)≠0:=by exact_mod_cast sn
  have gc:(g:ℂ)≠0:=by exact_mod_cast gn
  have mn:μ≠0:=by intro z;rw [z] at mu;nlinarith
  have hn:DC.enthalpy a≠0:=by unfold DC.enthalpy DC.energy DC.pressure;linarith
  have bc:= (DC.thermodynamics ha.le mu).2.1
  have eqs:=quadratic ha ht csc sc
  let p:=I/((s:ℂ)^2*(DC.b a:ℂ))
  have e:∀t:ℝ,I*(t:ℂ)/((s:ℂ)^2*(DC.b a:ℂ))=p*(t:ℂ):=fun t=>by dsimp [p];ring
  simp_rw [e] at eqs
  obtain ⟨x,y,v⟩:=regular_dc eqs.1 eqs.2
  have hx:=x.div_const ((g:ℂ)^2);rw [zero_div] at hx
  have hy:=y.div_const ((g:ℂ)^2);have hv:=v.div_const ((g:ℂ)^2)
  have eqy:(c:ℂ)/s/(g:ℂ)^2=((charge c μ g/Bfield s μ:ℝ):ℂ):=by unfold charge Bfield;push_cast;field_simp [sc,gc,show (μ:ℂ)≠0 by exact_mod_cast mn] <;> ring
  have eqv:-p/(g:ℂ)^2= -I*((enthalpy a g/(Bfield s μ)^2:ℝ):ℂ):=by
    dsimp [p,enthalpy,Bfield];rw [bc];push_cast
    field_simp [sc,gc,show (μ:ℂ)≠0 by exact_mod_cast mn,show (DC.enthalpy a:ℂ)≠0 by exact_mod_cast hn] <;> ring
  rw [eqy] at hy;rw [eqv] at hv
  exact ⟨hx,hy,hv.congr (fun t=>by ring)⟩
/-- The first dissipative coefficient is strictly positive, even when the Hall
coefficient vanishes. This extracts a real observable, not just a complex asymptotic. -/
theorem absorption {a g c s:ℝ}(ha:0<a)(ht:a<3)(cs:c^2+s^2=1)(sn:s≠0)(gn:g≠0):
    let L:ℝ:=(DC.h a)^2/(g^2*s^2*(DC.b a)^2)
    Tendsto (fun t:ℝ=>(xx c s (opt ha.le ht t)).re/g^2/t^2) (𝓝[≠] 0) (𝓝 L) ∧ 0<L:=by
  have bc:0<DC.b a:=by unfold DC.b;positivity
  have hp:=DC.hp ha.le ht
  have q:=(quadratic ha ht (c:= (c:ℂ)) (s:=(s:ℂ)) (by exact_mod_cast cs) (by exact_mod_cast sn)).1
  have r:=Complex.continuous_re.continuousAt.tendsto.comp q
  have e:((DC.h a:ℂ)^2/((s:ℂ)^2*(DC.b a:ℂ)^2)).re=(DC.h a)^2/(s^2*(DC.b a)^2):=by
    rw [show (DC.h a:ℂ)^2/((s:ℂ)^2*(DC.b a:ℂ)^2)=((((DC.h a)^2/(s^2*(DC.b a)^2):ℝ)):ℂ) by push_cast; rfl];rfl
  change Tendsto _ _ (𝓝 (((DC.h a:ℂ)^2/((s:ℂ)^2*(DC.b a:ℂ)^2)).re)) at r
  rw [e] at r;have rg:=r.div_const (g^2)
  have v:(DC.h a)^2/(s^2*(DC.b a)^2)/g^2=(DC.h a)^2/(g^2*s^2*(DC.b a)^2):=by ring
  rw [v] at rg
  refine ⟨rg.congr (fun t=>?_),(div_pos (sq_pos_of_pos hp) (mul_pos (mul_pos (sq_pos_of_ne_zero gn) (sq_pos_of_ne_zero sn)) (sq_pos_of_pos bc)))⟩
  change ((xx _ _ _+I*(t:ℂ)/((s:ℂ)^2*(DC.b a:ℂ)))/(t:ℂ)^2).re/g^2=_
  rw [show (t:ℂ)^2=((t^2:ℝ):ℂ) by push_cast; rfl,
      show (s:ℂ)^2*(DC.b a:ℂ)=((s^2*DC.b a:ℝ):ℂ) by push_cast; rfl]
  simp only [Complex.div_ofReal_re,Complex.add_re,Complex.mul_re,I_re,I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_div,add_zero];ring
end AdS4CFT3.Planar.Dyon
