import AdS4CFT3.HydroChargeSimple
import AdS4CFT3.HydroSoundModalResidue
import AdS4CFT3.PlanarKubo
/-! # Sound-free charge response and the independently derived incoherent conductivity
At the third longitudinal mode the unit electric source leaves a nonzero
diffusive residue; at leading order the metric source and stress response
drop out. No constitutive equation is imposed to manufacture the weight. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 585000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Charge
open Sound
lemma invol(a:ℝ)(p:E):Double.other a (Double.other a p)=p:=by unfold Double.other;apply Prod.ext <;> dsimp only <;> ring
lemma twin{a:ℝ}(h:0<a)(ha:a<3)(w:E):Double.other a (minus h ha w)=plus h ha w:=invol a _
def shape{a:ℝ}(h:0<a)(ha:a<3)(ν:ℂ)(v w:E):E:=(AUV h ha w/vertical h ha w) • weights a ν (minus h ha w) v
lemma gapMinus0{a:ℝ}(h:0<a)(ha:a<3):gap a (minus h ha 0)= -c0 a:=by
 change gap a (minus h ha (0,0))=_;unfold gap cplus cminus;rw[twin,mLine];unfold Double.zeroO;rw[Double.othermix,pLine];simp[mix]
lemma weights0{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(nn:ν≠0)(v:E):weights a ν (minus h ha 0) v=(0,v.2):=by
 have cc:cplus a (minus h ha 0)=0:=by unfold cplus minus;rw[Double.othermix];change -(Variation.tt h ha 0)=0;rw[Variation.tzero,neg_zero]
 have c:cminus a (minus h ha 0)=c0 a:=by unfold cminus;rw[twin];change c0 a+Variation.tt h ha 0=_;rw[Variation.tzero,add_zero]
 have k:K a (minus h ha 0).1=0:=by unfold minus;rw[Double.sameK];change K a (Variation.tt h ha 0)=_;rw[Variation.tzero];simp[K]
 unfold weights;rw[k,c,cc,gapMinus0];unfold lin;apply Prod.ext <;> dsimp only <;> field_simp[nn,Variation.cn h] <;> ring
lemma norm0{a:ℝ}(h:0<a)(ha:a<3):AUV h ha 0/vertical h ha 0= -(DC.h a:ℂ)^2:=by
 have b:0<DC.b a:=by unfold DC.b;positivity
 have f:(dc a:ℂ)+1/(2*(DC.b a:ℂ))≠0:=by exact_mod_cast (add_pos (dcp h) (show 0<1/(2*DC.b a) by positivity)).ne'
 rw[(seed_values h ha).1,vzero];unfold stiffness;push_cast
 generalize (dc a:ℂ)+1/(2*(DC.b a:ℂ))=z at f ⊢
 field_simp[Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne',f] <;> ring
lemma shape0{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(nn:ν≠0)(v:E):shape h ha ν v 0=(0,-(DC.h a:ℂ)^2*v.2):=by
 unfold shape;rw[norm0,weights0 h ha nn];apply Prod.ext <;> simp
lemma gA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (fun w=>gap a (minus h ha w)) 0:=by
 have p:=mA h ha
 exact (analyticAt_const.fun_add (analyticAt_fst.comp p)).fun_sub (analyticAt_const.fun_add (analyticAt_fst.comp ((Double.opA a _).comp p)))
lemma wA{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(nn:ν≠0)(v:E):AnalyticAt ℂ (fun w=>weights a ν (minus h ha w) v) 0:=by
 have p:=mA h ha
 have c:AnalyticAt ℂ (fun w=>cplus a (minus h ha w)) 0:=analyticAt_const.fun_add (analyticAt_fst.comp p)
 have m:AnalyticAt ℂ (fun w=>cminus a (minus h ha w)) 0:=analyticAt_const.fun_add (analyticAt_fst.comp ((Double.opA a _).comp p))
 have l:AnalyticAt ℂ (fun w=>lin (cplus a (minus h ha w)) ν v) 0:=((c.fun_mul analyticAt_const).div_const).fun_sub analyticAt_const
 have Kp:AnalyticAt ℂ (fun w=>K a (minus h ha w).1) 0:=
  (((analyticAt_fst.comp p).fun_mul (analyticAt_const.fun_add (analyticAt_fst.comp p))).div_const)
 have gn:gap a (minus h ha 0)≠0:=gapMinus0 h ha ▸ neg_ne_zero.mpr (Variation.cn h)
 exact ((((analyticAt_const.fun_mul Kp).neg.fun_div (analyticAt_const.fun_mul (gA h ha)) (mul_ne_zero (by norm_num: (3:ℂ)≠0) gn)).fun_mul l)).prod
  ((m.fun_mul l).fun_div (analyticAt_const.fun_mul (gA h ha)) (mul_ne_zero nn gn))
theorem electric_weight{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(nn:ν≠0)(v:E):
 Tendsto (fun x:ℂ=>shape h ha ν v (core h ha x)) (𝓝 0) (𝓝 (0,-(DC.h a:ℂ)^2*v.2)):=by
 have vA:AnalyticAt ℂ (vertical h ha) 0:=((ContinuousLinearMap.apply ℂ ℂ ((0,1):E)).analyticAt _).comp (fullA h ha).fderiv
 have a:AnalyticAt ℂ (shape h ha ν v) 0:=(((analytic_traces h ha).1.fun_div vA (vzero h ha ▸ neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (stiffnessP h ha).ne')))).fun_smul (wA h ha nn v)
 rw[←shape0 h ha nn];exact a.continuousAt.tendsto.comp (coreT h ha)
theorem forced_diffusion{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(nn:ν≠0):
 ∀ᶠx in 𝓝[≠](0:ℂ),let p:=minus h ha (core h ha x)
 (∃v:E,v.1≠0 ∧ physicalRows ha ν p 0 v 1 0) ∧
 (∀v:E,Tendsto (fun s:ℂ=>(s-p.2) • drive ha ν (Double.freq p s) v) (𝓝[≠]p.2) (𝓝 (x • shape h ha ν v (core h ha x)))) ∧
 ∀ᶠs in 𝓝[≠]p.2,let z:=Double.freq p s
 ∀v:E,physicalRows ha ν z v (drive ha ν z v) (amp ha ν z v) (amp ha ν (Double.other a z) v):=by
 have t:=coreT h ha
 have gn:gap a (minus h ha 0)≠0:=gapMinus0 h ha ▸ neg_ne_zero.mpr (Variation.cn h)
 have cp0:cplus a (plus h ha 0)≠0:=by change c0 a+Variation.tt h ha 0≠0;rw[Variation.tzero,add_zero];exact Variation.cn h
 have cpA:AnalyticAt ℂ (fun w=>cplus a (plus h ha w)) 0:=analyticAt_const.fun_add (analyticAt_fst.comp (pA h ha))
 filter_upwards[genuine_mode h ha,(t.eventually (base h ha)).filter_mono nhdsWithin_le_nhds,
  (t.eventually (traces h ha)).filter_mono nhdsWithin_le_nhds,(t.eventually (verticalD h ha)).filter_mono nhdsWithin_le_nhds,
  (t.eventually (second_source h ha)).filter_mono nhdsWithin_le_nhds,(t.eventually (traceNonzero h ha)).filter_mono nhdsWithin_le_nhds,
  (t.eventually ((gA h ha).continuousAt.tendsto.eventually_ne gn)).filter_mono nhdsWithin_le_nhds,
  (t.eventually (cpA.continuousAt.tendsto.eventually_ne cp0)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x md b tr diff spec nz gp cmPos n
 have xn:x≠0:=n
 let w:=core h ha x;let p:=minus h ha w
 obtain ⟨k,_,u,e,wn,_,_⟩:=md
 have other:Double.other a p=plus h ha w:=twin h ha w
 have o:IsUnit (S ha (Double.other a p)):=other ▸ b.2.2.2.2.1
 have s:ev ha (Double.other a p)≠0:=other ▸ spec.1 ▸ mul_ne_zero (pow_ne_zero 2 xn) spec.2
 have cp:cplus a p≠0:=by change mix a (minus h ha (core h ha x)).1≠0;rw[b.2.2.1];exact mul_ne_zero (neg_ne_zero.mpr xn) b.2.2.2.1
 have cm:cminus a p≠0:=by change mix a (Double.other a p).1≠0;rw[other];exact cmPos
 have g:x*vertical h ha w≠0:=mul_ne_zero xn nz.2.2
 have ds:HasDerivAt (fun s=>ev ha (Double.freq p s)) (x*vertical h ha w) p.2:=diff xn
 have kn:K a p.1≠0:=by change K a (minus h ha (core h ha x)).1≠0;rw[k];exact xn
 refine ⟨sourcefree_rows h ha nn u cp gp kn e wn,?_,?_⟩
 · intro v
   have rr:=driven_matrix_residue ha ν u o e s g ds v
   have W0:W ha p 0=x^2*AUV h ha w:=(tr xn).2.1
   have coeff:W ha p 0/(x*vertical h ha w)=x*(AUV h ha w/vertical h ha w):=by rw[W0];field_simp[xn,nz.2.2] <;> ring
   rw[coeff,mul_smul] at rr;exact rr
 · filter_upwards[(frequency_residue ha u o e s g ds).1] with s ok
   dsimp only;intro v;exact forced_rows h ha nn ok.1 ok.2.1 cp cm gp ok.2.2.1 ok.2.2.2 v
end AdS4CFT3.Planar.Hydro.Charge
