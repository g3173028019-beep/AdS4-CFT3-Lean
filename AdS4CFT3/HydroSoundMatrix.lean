import AdS4CFT3.HydroSoundSimple
import AdS4CFT3.HydroSoundModalResidue
import AdS4CFT3.HydroSoundExterior
/-! # Physical sound poles of the charged density-response matrix
For each acoustic branch take the actual frequency residue at fixed nonzero
q, then q→0. The two sources are h^t_t and a_t; the two outputs are precisely
the subleading metric and electric coefficients π^t_t and π_t of EJL. A unit
metric source is independent of q (it is not a unit master invariant). The
normalization ν=Q²/μ is kept explicit for the choice of boundary electric unit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 590000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound
def Cgap{a:ℝ}(h:0<a)(ha:a<3)(w:E):=Cp h ha w+w.1^2*Tc h ha w
def coeff{a:ℝ}(h:0<a)(ha:a<3)(α ν:ℂ)(v w:E):=
 lin (Cp h ha w) ν v*nHat h ha α w/(vert h ha α w*Cgap h ha w)
def responseShape{a:ℝ}(h:0<a)(ha:a<3)(α ν:ℂ)(v w:E):E:=
 (-(4/3:ℂ)*coeff h ha α ν v w,-Tc h ha w/ν*coeff h ha α ν v w)
def hydroMatrix(a:ℝ)(α ν:ℂ)(v:E):E:=
 (-(4/3:ℂ)*(α*lin (c0 a) ν v),-(DC.b a:ℂ)/ν*(α*lin (c0 a) ν v))
lemma Cgap0{a:ℝ}(h:0<a)(ha:a<3):Cgap h ha 0=c0 a:=by unfold Cgap;rw[C0,sq0,zero_mul,add_zero]
lemma gapA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (Cgap h ha) 0:=(cA h ha).fun_add (sqA.fun_mul (TcA h ha))
lemma shapeA{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(ν:ℂ)(v:E):AnalyticAt ℂ (responseShape h ha α ν v) 0:=by
 have ln:AnalyticAt ℂ (fun w=>lin (Cp h ha w) ν v) 0:=by unfold lin;exact (((cA h ha).fun_mul analyticAt_const).div_const).fun_sub analyticAt_const
 have den:vert h ha α 0*Cgap h ha 0≠0:=by rw[vert0 h ha ac,Cgap0];exact mul_ne_zero (by norm_num) (Variation.cn h)
 have coef:AnalyticAt ℂ (coeff h ha α ν v) 0:=(ln.fun_mul (nA h ha α)).fun_div ((vertA h ha α).fun_mul (gapA h ha)) den
 exact (analyticAt_const.fun_mul coef).prod (((TcA h ha).neg.div_const).fun_mul coef)
lemma shape0{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(ν:ℂ)(v:E):
 responseShape h ha α ν v 0=hydroMatrix a α ν v:=by
 have eq:coeff h ha α ν v 0=α*lin (c0 a) ν v:=by
   unfold coeff;rw[C0,(chart_values h ha ac).1,vert0 h ha ac,Cgap0];field_simp[Variation.cn h] <;> ring
 unfold responseShape hydroMatrix;rw[eq,Tc0]
theorem measurable_weight{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(ν:ℂ)(v:E):
 Tendsto (fun q:ℂ=>responseShape h ha α ν v (q,eta h ha ac q)) (𝓝 0) (𝓝 (hydroMatrix a α ν v)):=by
 rw[←shape0 h ha ac];exact (shapeA h ha ac ν v).continuousAt.tendsto.comp (coreT h ha ac)
lemma shapeeq{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0){ν:ℂ}(nn:ν≠0):
 ∀ᶠw in 𝓝 (0:E),w.1≠0→let p:=arg h ha α w
 gap a p=Cgap h ha w ∧ gap a p≠0 ∧ ∀v:E,(W ha p 0/(w.1^2*vert h ha α w)) • weights a ν p v=w.1 • responseShape h ha α ν v w:=by
 have gn:Cgap h ha 0≠0:=Cgap0 h ha ▸ Variation.cn h
 filter_upwards[chart h ha α,trace_factorization h ha ac,chart_nonzero h ha ac,(gapA h ha).continuousAt.tendsto.eventually_ne gn] with w ch tr nz d qn
 let p:=arg h ha α w
 have c:cplus a p=Cp h ha w:=rfl
 have e:cminus a p= -(w.1^2*Tc h ha w):=(Double.othermix a p).trans (congrArg Neg.neg ch.2.1)
 have g:gap a p=Cgap h ha w:=by unfold gap Cgap;rw[c,e];ring
 refine ⟨g,g ▸ d,?_⟩;intro v
 have kr:K a p.1=w.1^2:=ch.1
 have wn:W ha p 0=w.1*nHat h ha α w:=(tr qn).1
 have vn:vert h ha α w≠0:=nz.2.2.2.1
 change (W ha p 0/_) • weights a ν p v=_;rw[wn]
 apply Prod.ext
 · change _*(-(4*K a p.1)/(3*gap a p)*lin (cplus a p) ν v)=w.1*(-(4/3:ℂ)*coeff h ha α ν v w)
   unfold coeff;rw[kr,g,c];field_simp[qn,d,vn] <;> ring
 · change _*(cminus a p*lin (cplus a p) ν v/(ν*gap a p))=w.1*(-Tc h ha w/ν*coeff h ha α ν v w)
   unfold coeff;rw[g,c,e];field_simp[qn,d,vn,nn] <;> ring
theorem driven_sound{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0){ν:ℂ}(nn:ν≠0):
 ∀ᶠq in 𝓝[≠](0:ℂ),let p:=point h ha ac q
 (∃v:E,v.1≠0 ∧ physicalRows ha ν p 0 v 1 0) ∧
 (∀v:E,Tendsto (fun s:ℂ=>(s-p.2) • drive ha ν (Double.freq p s) v) (𝓝[≠]p.2) (𝓝 (q • responseShape h ha α ν v (q,eta h ha ac q)))) ∧
 ∀ᶠs in 𝓝[≠]p.2,let z:=Double.freq p s
 ∀v:E,physicalRows ha ν z v (drive ha ν z v) (amp ha ν z v) (amp ha ν (Double.other a z) v):=by
 have t:=coreT h ha ac
 filter_upwards[physical_acoustic_mode h ha ac,(t.eventually (shapeeq h ha ac nn)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with q md sh nq
 have qn:q≠0:=nq;let p:=point h ha ac q
 obtain ⟨k,cp,cm,u,o,e,w,_,other,d,ds,_⟩:=md
 obtain ⟨_,gp,shp⟩:=sh qn
 have gg:q^2*dz h ha ac q≠0:=mul_ne_zero (pow_ne_zero 2 qn) d
 have ds':HasDerivAt (fun s=>ev ha (Double.freq p s)) (q^2*dz h ha ac q) p.2:=ds
 refine ⟨sourcefree_rows h ha nn u cp gp (k ▸ pow_ne_zero 2 qn) e w,?_,?_⟩
 · intro v;have m:=driven_matrix_residue ha ν u o e other gg ds' v
   have conv:(W ha p 0/(q^2*dz h ha ac q)) • weights a ν p v=q • responseShape h ha α ν v (q,eta h ha ac q):=shp v
   rw[conv] at m;exact m
 · filter_upwards[(frequency_residue ha u o e other gg ds').1] with s cond
   dsimp only;intro v;exact forced_rows h ha nn cond.1 cond.2.1 cp cm gp cond.2.2.1 cond.2.2.2 v
theorem nonzero_rank_one(a:ℝ){α ν:ℂ}(an:α≠0)(h:0<a)(nn:ν≠0):
 hydroMatrix a α ν (1,c0 a/(8*ν))=0 ∧ (hydroMatrix a α ν (1,0)).1= -c0 a*α/6 ∧
 (hydroMatrix a α ν (1,0)).1≠0 ∧ ∀v:E,(hydroMatrix a α ν v).2=(3*(DC.b a:ℂ)/(4*ν))*(hydroMatrix a α ν v).1:=by
 have l:lin (c0 a) ν ((1,c0 a/(8*ν)):E)=0:=by unfold lin;dsimp only;field_simp[nn] <;> ring
 have r:(hydroMatrix a α ν (1,0)).1= -c0 a*α/6:=by unfold hydroMatrix lin;dsimp only;ring
 refine ⟨?_,r,r ▸ div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Variation.cn h)) an) (by norm_num),?_⟩
 · unfold hydroMatrix;rw[l];apply Prod.ext <;> simp
 · intro v;unfold hydroMatrix;dsimp only;ring
end AdS4CFT3.Planar.Hydro.Sound
