import AdS4CFT3.HorizonRNQuotientJacobian
/-! # Pure energy pole-skipping in the ordinary physical (k²,−iω) plane
At Q²=3/5, the actual source and expectation themselves form holomorphic
local coordinates. The two divisors cross transversely, with no spectral
cover needed for the final statement. The Green function extends from
the simultaneous two-source Einstein-Maxwell problem on regular charts. -/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Metric Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient
open Mode Angular Skipping
def back:E→E:=nonsingular.localInverse map iso 0
lemma back0:back 0=0:=by simpa only[back,map0] using nonsingular.localInverse_apply_image
lemma backA:AnalyticAt ℂ back 0:=by
 let R:=nonsingular.toOpenPartialHomeomorph map
 have hs:(0:E)∈R.source:=nonsingular.mem_toOpenPartialHomeomorph_source
 have q:=R.analyticAt_symm' hs (show AnalyticAt ℂ R 0 from mapA) (i:=iso) (show fderiv ℂ R 0=iso from nonsingular.hasFDerivAt.fderiv)
 change AnalyticAt ℂ back (map 0) at q;simpa only[map0] using q
lemma leftInv:∀ᶠp in 𝓝 (0:E),back (map p)=p:=nonsingular.eventually_left_inverse
lemma rightInv:∀ᶠp in 𝓝 (0:E),map (back p)=p:=by rw[←map0];exact nonsingular.eventually_right_inverse
def phys(p:E):E:=(K p,S p)
def point:E:=(-c,κ a)
def chart(P:E):E:=((12/5:ℂ)*(P.1+c),P.2-κ a)
theorem physical_parameters(P:E):phys (chart P)=P:=by
 apply Prod.ext <;> simp only[phys,chart,K,S,c,kE,Prod.fst,Prod.snd] <;> ring
lemma chart_phys(p:E):chart (phys p)=p:=by
 apply Prod.ext <;> simp only[phys,chart,K,S,c,kE,Prod.fst,Prod.snd] <;> ring
lemma phys0:phys 0=point:=by apply Prod.ext <;> simp[point,phys,K,S,c,kE]
lemma chart0:chart point=0:=by rw[←phys0,chart_phys]
lemma physA{p:E}:AnalyticAt ℂ phys p:=(analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_fst)).prod (analyticAt_const.fun_add analyticAt_snd)
lemma chartA{p:E}:AnalyticAt ℂ chart p:=(analyticAt_const.fun_mul (analyticAt_fst.fun_add analyticAt_const)).prod (analyticAt_snd.fun_sub analyticAt_const)
def data(P:E):E:=map (chart P)
def solve(y:E):E:=phys (back y)
def obs(P:E):ℂ:=green (chart P)
lemma data0:data point=0:=by rw[data,chart0,map0]
lemma solve0:solve 0=point:=by rw[solve,back0,phys0]
theorem physical_biholomorphic:
 AnalyticAt ℂ data point ∧ AnalyticAt ℂ solve 0 ∧
 (∀ᶠP in 𝓝 point,solve (data P)=P) ∧ (∀ᶠy in 𝓝 (0:E),data (solve y)=y):=by
 have d:AnalyticAt ℂ data point:=by have m:AnalyticAt ℂ map (chart point):=chart0 ▸ mapA;exact m.comp chartA
 have s:AnalyticAt ℂ solve 0:=physA.comp backA
 have l:=(chartA (p:=point)).continuousAt.tendsto;rw[chart0] at l
 refine ⟨d,s,?_,?_⟩
 · filter_upwards[l.eventually leftInv] with P e;unfold solve data;rw[e,physical_parameters]
 · filter_upwards[rightInv] with y e;unfold data solve;rw[chart_phys,e]
def zeros(z:ℂ):=solve (0,z)
def poles(z:ℂ):=solve (z,0)
def rays(g z:ℂ):=solve (g*z,z)
theorem physical_divisors:
 AnalyticAt ℂ zeros 0 ∧ AnalyticAt ℂ poles 0 ∧ zeros 0=point ∧ poles 0=point ∧
 (∀ᶠz in 𝓝 (0:ℂ),data (zeros z)=(0,z) ∧ data (poles z)=(z,0)):=by
 have f:AnalyticAt ℂ (fun z:ℂ=>((0:ℂ),z)) 0:=analyticAt_const.prod analyticAt_id
 have g:AnalyticAt ℂ (fun z:ℂ=>(z,(0:ℂ))) 0:=analyticAt_id.prod analyticAt_const
 have s:=physical_biholomorphic.2.1
 exact ⟨s.comp (f:=fun z:ℂ=>((0:ℂ),z)) (x:=0) f,s.comp (f:=fun z:ℂ=>(z,(0:ℂ))) (x:=0) g,solve0,solve0,(f.continuousAt.tendsto.eventually physical_biholomorphic.2.2.2).and (g.continuousAt.tendsto.eventually physical_biholomorphic.2.2.2)⟩
theorem schwarz_ratio:∃r:ℝ,0<r ∧ ∀A B:ℂ,‖A‖<r→‖B‖<r→
 data (solve (A,B))=(A,B) ∧ obs (solve (A,B))=A/B:=by
 obtain ⟨r,rp,h⟩:=Metric.eventually_nhds_iff_ball.mp physical_biholomorphic.2.2.2
 refine ⟨r,rp,?_⟩;intro A B ax byy
 have aq:dist A 0<r:=by simpa using ax
 have bq:dist B 0<r:=by simpa using byy
 have e:=h (A,B) (show (A,B)∈Metric.ball (0:E) r from max_lt aq bq)
 have n:numerator (chart (solve (A,B)))=A:=congrArg Prod.fst e
 have s:source (chart (solve (A,B)))=B:=congrArg Prod.snd e
 refine ⟨e,?_⟩;unfold obs green;rw[n,s]
lemma downstairs{P:E→Prop}(h:∀ᶠp in 𝓝 (0:E),P p):∀ᶠq in 𝓝 (0:E),∀t:ℂ,t^2=q.1→P (t,q.2):=by
 obtain ⟨r,rp,hr⟩:=Metric.eventually_nhds_iff_ball.mp h
 have h1:∀ᶠq in 𝓝 (0:E),‖q.1‖<r^2:=continuous_fst.norm.continuousAt.tendsto.eventually_lt_const (by change ‖(0:ℂ)‖<r^2;rw[norm_zero];positivity)
 have h2:∀ᶠq in 𝓝 (0:E),‖q.2‖<r:=continuous_snd.norm.continuousAt.tendsto.eventually_lt_const (by change ‖(0:ℂ)‖<r;rw[norm_zero];exact rp)
 filter_upwards[h1,h2] with q e f t ht;apply hr
 have eq:=congrArg norm ht;rw[norm_pow] at eq
 have ta:dist t 0<r:=by rw[dist_zero_right];nlinarith[norm_nonneg t]
 have bq:dist q.2 (0:ℂ)<r:=by rw[dist_zero_right];exact f
 exact max_lt ta bq
theorem matches_retarded_physical:∀ᶠP in 𝓝 point,∀t:ℂ,t^2=(chart P).1→t≠0→(data P).2≠0→
 metric (t,(chart P).2)=obs P:=by
 have tr:=(chartA (p:=point)).continuousAt.tendsto;rw[chart0] at tr
 filter_upwards[tr.eventually (downstairs same_source_response)] with P h t e nt ds
 have H:lift (t,(chart P).2)=chart P:=by apply Prod.ext <;> simp[lift,e]
 have g:=h t e nt;rw[H] at g;exact g ds
end AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient

