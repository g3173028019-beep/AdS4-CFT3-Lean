import AdS4CFT3.PlanarCyclotronQuasinormal
/-! # Two damped helicities and uniqueness of the local frequency branch
The negative-frequency pole follows from the conjugate polarization's exact
λ→−λ switch. We do not infer claims about other modes away from the origin. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon.Cyclotron
open Complex Filter Set
open scoped Topology
lemma branch_unique {a:ℝ}(ha:0<a)(ht:a<3):
    let p:=branch ha ht;let A:=ComplexMode.reg ha.le ht
    ∀ᶠ z:ℂ in 𝓝 0,∀l:ℂ,Pole.D (DC.b a) A l z=0→p.root l=z:=by
  let p:=branch ha ht;let A:=ComplexMode.reg ha.le ht
  have k:= (Pole.kAna (ComplexMode.reg_holomorphic ha.le ht) (DC.b a:ℂ)).continuousAt.tendsto
  rw [Pole.kzero] at k
  have bn:(DC.b a:ℂ)≠0:=by exact_mod_cast (show 0<DC.b a by unfold DC.b;positivity).ne'
  filter_upwards [p.left,k.eventually_ne bn] with z le n l zero
  have e:Pole.par (DC.b a) A z=l:=(div_eq_iff n).mpr (sub_eq_zero.mp zero)
  rw [←e];exact le
lemma center_neg(b l:ℝ):center b (-l)= -center b l:=by simp [center,si,co]
lemma width_neg(b H l:ℝ):width b H (-l)=width b H l:=by simp [width,si,co,neg_sq]
lemma negative_path:Tendsto (fun l:ℝ=> -l) (𝓝[≠] 0) (𝓝[≠] 0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have z:Tendsto (fun x:ℝ=>x) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [neg_zero] using z.neg
  · filter_upwards [self_mem_nhdsWithin] with l h;exact neg_ne_zero.mpr (show l≠0 from h)
theorem both_frequencies {a:ℝ}(ha:0<a)(ht:a<3):
    let b:=DC.b a;let H:=(DC.h a)^2;let p:=branch ha ht
    Tendsto (fun l:ℝ=>(p.root (l:ℂ)-(center b l:ℂ))/(width b H l:ℂ)) (𝓝[≠] 0) (𝓝 (-I)) ∧
    Tendsto (fun l:ℝ=>(p.root (-(l:ℂ))+(center b l:ℂ))/(width b H l:ℂ)) (𝓝[≠] 0) (𝓝 (-I)):=by
  have q:=pole_frequency ha ht
  exact ⟨q,by simpa only [Function.comp_def,center_neg,width_neg,Complex.ofReal_neg,sub_neg_eq_add] using q.comp negative_path⟩
lemma width_pos{a l:ℝ}(ha:0<a)(ht:a<3)(ln:l≠0):0<width (DC.b a) ((DC.h a)^2) l:=by
  have b:0<DC.b a:=by unfold DC.b;positivity
  unfold width;exact mul_pos (mul_pos b (sq_pos_of_pos (DC.hp ha.le ht))) (sq_pos_of_ne_zero (mul_ne_zero ln (cp l).ne'))
theorem retarded_sign {a:ℝ}(ha:0<a)(ht:a<3):
    let p:=branch ha ht
    ∀ᶠ l:ℝ in 𝓝[≠] 0,(p.root (l:ℂ)).im<0 ∧ (p.root (-(l:ℂ))).im<0:=by
  obtain ⟨plus,minus⟩:=both_frequencies ha ht
  have v:=Complex.continuous_im.continuousAt.tendsto.comp plus
  have w:=Complex.continuous_im.continuousAt.tendsto.comp minus
  rw [Complex.neg_im,I_im] at v w
  filter_upwards [v.eventually_lt_const (by norm_num:(-1:ℝ)<0),w.eventually_lt_const (by norm_num:(-1:ℝ)<0),self_mem_nhdsWithin] with l up dn ln
  have γ:=width_pos ha ht (show l≠0 from ln)
  simp only [Function.comp_apply,Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,Complex.add_im,sub_zero,add_zero] at up dn
  exact ⟨by simpa only [zero_mul] using (div_lt_iff₀ γ).mp up,by simpa only [zero_mul] using (div_lt_iff₀ γ).mp dn⟩
end AdS4CFT3.Planar.Dyon.Cyclotron
