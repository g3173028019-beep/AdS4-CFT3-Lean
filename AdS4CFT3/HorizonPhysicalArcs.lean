import AdS4CFT3.HorizonArcTraces
import AdS4CFT3.HorizonFiniteInfall
/-! # Genuine neutral pole and zero arcs through the energy-density chaos point
Parameters are real K=k² and s=−iω, with x=s−K²/6. On the open side x<0,
K<−3 and the retarded EF selection is unique on the full radial interval.
The pole assertion uses projective boundary data, never division by zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Arcs
open Graph OddK Infall
noncomputable def zeroArc:Arc rz (-3):=Classical.choice (exists_arc rz_lip (-3))
noncomputable def poleArc:Arc rp (-3):=Classical.choice (exists_arc rp_lip (-3))
lemma core_M_neg:M Paths.star (-3)<0:=by rw[center_M];nlinarith [show 0<core 0 from Real.exp_pos _]
lemma freqC:Continuous (fun p:ℝ×ℝ=>freq p.1 p.2):=by unfold freq Darboux.special;fun_prop
def OpenBox(k x:ℝ):Prop:=k∈Ioo (-4:ℝ) (-2) ∧ x∈Ioo (-1:ℝ) 1 ∧ freq k x∈Ioo (1:ℝ) 2
lemma OpenBox.box {k x:ℝ}(h:OpenBox k x):InBox k x:=⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.1.le,h.2.1.2.le⟩,⟨h.2.2.1.le,h.2.2.2.le⟩⟩
lemma openB:IsOpen {p:ℝ×ℝ|OpenBox p.1 p.2}:=(isOpen_Ioo.preimage continuous_fst).inter ((isOpen_Ioo.preimage continuous_snd).inter (isOpen_Ioo.preimage freqC))
lemma open_core:OpenBox (-3) 0:=by norm_num [OpenBox,freq,Darboux.special]
lemma near{R:ℝ→ℝ→ℝ}(r:Arc R (-3))(rl:BoundedLip R)(rp:0<R (-3) 0):
 ∀ᶠ x in 𝓝[<](0:ℝ),OpenBox (r.k x) x ∧ |x|<r.r ∧ r.k x< -3 ∧ M (freq (r.k x) x) (r.k x)<0 ∧ x≠0:=by
  have p: Tendsto (fun x:ℝ=>(r.k x,x)) (𝓝 0) (𝓝 ((-3:ℝ),(0:ℝ))):=by
    simpa only [r.center] using r.tangent.continuousAt.tendsto.prodMk_nhds (show Tendsto (fun x:ℝ=>x) (𝓝 0) (𝓝 0) from tendsto_id)
  have box:∀ᶠ x:ℝ in 𝓝 0,OpenBox (r.k x) x:=p.eventually (openB.mem_nhds open_core)
  have m0:ext M (-3) 0<0:=by rw[ext_id core_box,freq_core];exact core_M_neg
  have m:∀ᶠ x:ℝ in 𝓝 0,ext M (r.k x) x<0:=(M_lip.cont.continuousAt.tendsto.comp p).eventually (gt_mem_nhds m0)
  have pos:∀ᶠ x:ℝ in 𝓝 0,0<R (r.k x) x:=(rl.cont.continuousAt.tendsto.comp p).eventually (lt_mem_nhds rp)
  have E0:∀ᶠ x:ℝ in 𝓝 0,x∈Ioo (-r.r) r.r:=Ioo_mem_nhds (by linarith [r.rpos]) r.rpos
  have r0:∀ᶠ x:ℝ in 𝓝 0,|x|<r.r:=E0.mono (fun _ h=>abs_lt.mpr h)
  have E:∀ᶠ x:ℝ in 𝓝 0,OpenBox (r.k x) x ∧ |x|<r.r ∧ 0<R (r.k x) x ∧ ext M (r.k x) x<0:=by filter_upwards[box,r0,pos,m] with x a b c d using ⟨a,b,c,d⟩
  filter_upwards[E.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=Iio (0:ℝ))] with x hx lx
  have neg:x<0:=lx;obtain ⟨a,b,c,d⟩:=hx
  rw [ext_id a.box] at d
  refine ⟨a,b,?_,d,neg.ne⟩
  calc r.k x= -3+x*R (r.k x) x:=r.fixed x b
       _ < _:=by linarith [mul_neg_of_neg_of_pos neg c]
def IsResponseZero(K s:ℝ):Prop:=
 (∃Y P C:ℝ→ℝ,FiniteEF K s Y P C ∧ Y 0=0 ∧ P 0≠0) ∧
 ∀Y P C:ℝ→ℝ,FiniteEF K s Y P C→Y 0=0
def IsResponsePole(K s:ℝ):Prop:=
 (∃Y P C:ℝ→ℝ,FiniteEF K s Y P C ∧ Y 0≠0 ∧ P 0=s*Y 0) ∧
 ∀Y P C:ℝ→ℝ,FiniteEF K s Y P C→P 0=s*Y 0
lemma zero_witness{k x:ℝ}(h:InBox k x)(ks:k< -3)(z:A (freq k x) k=0)(b:B (freq k x) k≠0):
 IsResponseZero k (freq k x):=by
  refine ⟨⟨_,_,_,sound_finite h.2.2.1 h.1,z,b⟩,?_⟩
  intro Y P C r;have t:=uv_projective h.2.2.1 h.1 ks r;rw[z,mul_zero] at t;exact (mul_eq_zero.mp t.symm).resolve_left b
lemma pole_witness{k x:ℝ}(h:InBox k x)(ks:k< -3)(z:source k x=0)(b:B (freq k x) k≠0):
 IsResponsePole k (freq k x):=by
  have e:B (freq k x) k=freq k x*A (freq k x) k:=sub_eq_zero.mp z
  have nn:A (freq k x) k≠0:=fun a=>b (by rw[e,a,mul_zero])
  refine ⟨⟨_,_,_,sound_finite h.2.2.1 h.1,nn,e⟩,?_⟩
  intro Y P C r;have t:=uv_projective h.2.2.1 h.1 ks r
  apply mul_right_cancel₀ nn;rw[e] at t;linear_combination (norm:=ring) t
lemma nzB{k x:ℝ}(b:M (freq k x) k<0)(z:x≠0):B (freq k x) k≠0:=by rw[B_trace,x_freq];exact mul_ne_zero z b.ne
theorem response_zero_arc:∀ᶠ x in 𝓝[<](0:ℝ),IsResponseZero (zeroArc.k x) (freq (zeroArc.k x) x):=by
  filter_upwards[near zeroArc rz_lip tangents.1] with x h
  exact zero_witness h.1.box h.2.2.1 ((zero_iff h.1.box).2 (zeroArc.fixed x h.2.1)) (nzB h.2.2.2.1 h.2.2.2.2)
theorem response_pole_arc:∀ᶠ x in 𝓝[<](0:ℝ),IsResponsePole (poleArc.k x) (freq (poleArc.k x) x):=by
  filter_upwards[near poleArc rp_lip (tangents.1.trans tangents.2)] with x h
  exact pole_witness h.1.box h.2.2.1 ((pole_iff h.1.box).2 (poleArc.fixed x h.2.1)) (nzB h.2.2.2.1 h.2.2.2.2)
theorem crossing:(zeroArc.k 0,poleArc.k 0)=(-3,-3) ∧
 HasDerivAt zeroArc.k (L Paths.star (-3)/3) 0 ∧
 HasDerivAt poleArc.k (L Paths.star (-3)/3-(2/9)*M Paths.star (-3)) 0 ∧
 0<L Paths.star (-3)/3 ∧ L Paths.star (-3)/3<L Paths.star (-3)/3-(2/9)*M Paths.star (-3):=by
  refine ⟨by rw[zeroArc.center,poleArc.center],rz_core ▸ zeroArc.tangent,?_,?_,?_⟩
  · simpa only [rp_core,rz_core] using poleArc.tangent
  · simpa only [rz_core] using tangents.1
  · simpa only [rp_core,rz_core] using tangents.2
end AdS4CFT3.Planar.Hor.Arcs
