import AdS4CFT3.PlanarComplexContinuation
import AdS4CFT3.PlanarCyclotronPoleOrder
import AdS4CFT3.PlanarCyclotronResonance
/-! # The actual simple cyclotron pole and its holographic damping
We use the proved Holomorphic Maxwell/Volterra germ. The simple pole belongs
to the continuation of the true infalling circular conductivity, not a fitted
Lorentzian. It is local at small field and frequency; no statement is made
about the rest of the quasinormal spectrum. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon.Cyclotron
open Complex Filter Set
open scoped Topology
def branch {a:ℝ}(ha:0<a)(ht:a<3):Pole.Branch (DC.b a) (ComplexMode.reg ha.le ht):=
  (Pole.branch_exists (ComplexMode.reg_holomorphic ha.le ht) (by exact_mod_cast (show 0<DC.b a by unfold DC.b;positivity).ne')).some
lemma heq {b w:ℂ}(nz:w≠0)(A:ℂ→ℂ)(l:ℂ):hm l (I*b/w+A w)=Pole.response b A l w:=by
  have n:I*b/w+A w+I*l=Pole.N b A l w/w:=by unfold Pole.N;field_simp [nz] <;> ring
  have d:1+I*l*(I*b/w+A w)=Pole.D b A l w/w:=by
    unfold Pole.D Pole.K;field_simp [nz];linear_combination (norm:=ring) (l*b)*I_sq
  unfold hm Pole.response;rw [n,d];exact div_div_div_cancel_right₀ nz _ _
lemma cast_punctured:Tendsto (fun l:ℝ=>(l:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · exact frequency0
  · filter_upwards [self_mem_nhdsWithin] with t h;change (t:ℂ)≠0;exact_mod_cast (show t≠0 from h)
theorem retarded_germ {a:ℝ}(ha:0<a)(ht:a<3){l:ℝ}(ln:l≠0):
    ∀ᶠ w:ℝ in 𝓝[≠] 0,SX ha.le ht l w-I*SY ha.le ht l w=Pole.response (DC.b a) (ComplexMode.reg ha.le ht) l w:=by
  have cc:(co l:ℂ)≠0:=by exact_mod_cast (cp l).ne'
  have sn:si l≠0:=mul_ne_zero ln (cp l).ne'
  have cs:(co l:ℂ)^2+(si l:ℂ)^2=1:=by exact_mod_cast unit l
  have sl:(si l:ℂ)=(l:ℂ)*(co l:ℂ):=by unfold si;push_cast;rfl
  filter_upwards [regular_inputs ha ht cs (by exact_mod_cast sn),(ComplexMode.agrees ha.le ht).filter_mono (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))] with w nz e
  let S:=opt ha.le ht w
  have m:(co l:ℂ)+I*(si l:ℂ)*S=(co l:ℂ)*(1+I*(l:ℂ)*S):=by rw [sl];ring
  have p:(co l:ℂ)-I*(si l:ℂ)*S=(co l:ℂ)*(1-I*(l:ℂ)*S):=by rw [sl];ring
  have de0:((co l:ℂ)*(1+I*(l:ℂ)*S))*((co l:ℂ)*(1-I*(l:ℂ)*S))≠0:=by rw [←m,←p,←de_pair];exact nz.2.2
  have h:=channels cs cc sl ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp de0).1).2) ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp de0).2).2)
  change xx (co l) (si l) S-I*xy (co l) (si l) S=_
  rw [h.2.1];dsimp only [S];rw [electric];unfold Fr;rw [←e];exact heq nz.1 _ _
theorem pole_frequency {a:ℝ}(ha:0<a)(ht:a<3):
    let b:=DC.b a;let H:=(DC.h a)^2;let p:=branch ha ht
    Tendsto (fun l:ℝ=>(p.root (l:ℂ)-(center b l:ℂ))/(width b H l:ℂ)) (𝓝[≠] 0) (𝓝 (-I)):=by
  let b:=DC.b a;let H:=(DC.h a)^2;let p:=branch ha ht
  have bp:0<b:=by dsimp [b,DC.b];positivity
  have hp:0<H:=sq_pos_of_pos (DC.hp ha.le ht)
  have bn:(b:ℂ)≠0:=by exact_mod_cast bp.ne'
  have hn:(H:ℂ)≠0:=by exact_mod_cast hp.ne'
  have q:=(Pole.quadratic_shift (ComplexMode.reg_holomorphic ha.le ht) bn p).2.comp cast_punctured
  have a0:ComplexMode.reg ha.le ht 0=(H:ℂ):=by simpa only [H,Complex.ofReal_pow] using (ComplexMode.physical_germ ha.le ht).2.1
  rw [a0] at q
  have r:=(((frequency0.pow 2).const_add 1).div_const ((b:ℂ)*H)).mul q |>.add (frequency0.div_const (H:ℂ))
  have c:((1+(0:ℂ)^2)/((b:ℂ)*H))*(-I*b*H)+0/H= -I:=by field_simp [bn,hn] <;> ring
  rw [c] at r
  apply r.congr';filter_upwards [self_mem_nhdsWithin] with l hl
  have nc:(l:ℂ)≠0:=by exact_mod_cast (show l≠0 from hl)
  change (1+(l:ℂ)^2)/((b:ℂ)*H)*((p.root l-(b:ℂ)*l)/(l:ℂ)^2)+(l:ℂ)/H=(p.root l-(center b l:ℂ))/(width b H l:ℂ)
  rw [(angular b H l).1,(angular b H l).2];push_cast
  field_simp [bn,hn,nc,show (1:ℂ)+(l:ℂ)^2≠0 by exact_mod_cast (show (1:ℝ)+l^2≠0 by positivity)] <;> ring
theorem simple_pole {a:ℝ}(ha:0<a)(ht:a<3):
    let b:ℂ:=DC.b a;let A:=ComplexMode.reg ha.le ht;let p:=branch ha ht
    (∀ᶠ l:ℂ in 𝓝 0, meromorphicOrderAt (Pole.response b A l) (p.root l)=(-1:WithTop ℤ) ∧
      Pole.residue p l≠0 ∧ Tendsto (fun z:ℂ=>(z-p.root l)*Pole.response b A l z) (𝓝[≠] p.root l) (𝓝 (Pole.residue p l))) ∧
    Tendsto (Pole.residue p) (𝓝 0) (𝓝 (I*b)):=by
  have bp:0<DC.b a:=by unfold DC.b;positivity
  exact ⟨(Pole.actual_order (ComplexMode.reg_holomorphic ha.le ht) (by exact_mod_cast bp.ne') (branch ha ht)).mono (fun _ h=>h.2),
    Pole.residue_limit (ComplexMode.reg_holomorphic ha.le ht) (branch ha ht)⟩
end AdS4CFT3.Planar.Dyon.Cyclotron
