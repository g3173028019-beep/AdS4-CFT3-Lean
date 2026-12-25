import AdS4CFT3.HydroSoundMatrix
import AdS4CFT3.HydroPolarSpecial
import AdS4CFT3.HydroIsolateGraph
/-! # Uniform cubic root control for the physical sound sector
In the full unscaled parameters (q,s), the exact Robin equation for z=s/q
is monic with bounded variable coefficients. This controls even hypothetical
extra branches with unbounded acoustic slope. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 570000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound.Iso
open Variation
def raw{a:ℝ}(h:0<a)(ha:a<3)(p:E):E:=(tt h ha (p.1^2),p.2)
def g{a:ℝ}(h:0<a)(ha:a<3)(p:E):=gm ha (raw h ha p)
def l{a:ℝ}(h:0<a)(ha:a<3)(p:E):=Tc h ha p*hm ha (raw h ha p)
def j{a:ℝ}(h:0<a)(ha:a<3)(p:E):=Double.Jsrc ha (raw h ha p)/(2*Cp h ha p)
def ca{a:ℝ}(h:0<a)(ha:a<3)(p:E):= -p.1*l h ha p/g h ha p
def cc{a:ℝ}(h:0<a)(ha:a<3)(p:E):=p.1*(j h ha p-l h ha p/2)/g h ha p
def monic{a:ℝ}(h:0<a)(ha:a<3)(p:E)(z:ℂ):=z^3-ca h ha p*z^2+z/2-cc h ha p
lemma raw0{a:ℝ}(h:0<a)(ha:a<3):raw h ha 0=0:=by unfold raw;rw[sq0,tzero];rfl
lemma rawA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (raw h ha) 0:=((sq0 ▸ tA h ha).comp (f:=fun v:E=>v.1^2) (x:=0) sqA).prod analyticAt_snd
lemma gA'{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (g h ha) 0:=(raw0 h ha ▸ Hydro.gA ha).comp (f:=raw h ha) (x:=0) (rawA h ha)
lemma lA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (l h ha) 0:=(TcA h ha).fun_mul ((raw0 h ha ▸ Hydro.hA ha).comp (f:=raw h ha) (x:=0) (rawA h ha))
lemma jA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (j h ha) 0:=
 ((raw0 h ha ▸ Double.normalA ha (Sunit0 ha)).comp (f:=raw h ha) (x:=0) (rawA h ha)).fun_div (analyticAt_const.fun_mul (cA h ha)) (by rw[C0];exact mul_ne_zero (by norm_num) (cn h))
lemma g0{a:ℝ}(h:0<a)(ha:a<3):g h ha 0=1:=by unfold g;rw[raw0,gm0]
lemma coA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (ca h ha) 0 ∧ AnalyticAt ℂ (cc h ha) 0:=by
 have nn:g h ha 0≠0:=g0 h ha ▸ one_ne_zero
 exact ⟨(analyticAt_fst.neg.fun_mul (lA h ha)).fun_div (gA' h ha) nn,(analyticAt_fst.fun_mul ((jA h ha).fun_sub ((lA h ha).div_const))).fun_div (gA' h ha) nn⟩
lemma seed{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):monic h ha 0 z=z*(z-speed)*(z+speed):=by
 unfold monic ca cc;change z^3-(-(0:ℂ)*_/_)*z^2+z/2-((0:ℂ)*_/_)=_
 linear_combination (norm:=ring) z*acoustic_pair.1
lemma line0{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):monic h ha 0 z=z^3+z/2:=by unfold monic ca cc;change z^3-(-(0:ℂ)*_/_)*z^2+z/2-((0:ℂ)*_/_)=_;ring
lemma mc{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):ContinuousAt (fun (v:E × ℂ)=>monic h ha v.1 v.2) (0,z):=by
 have p:AnalyticAt ℂ (fun (t:E × ℂ)=>t.1) ((0:E),z):=analyticAt_fst
 have y:AnalyticAt ℂ (fun (t:E × ℂ)=>t.2) ((0:E),z):=analyticAt_snd
 have a:=((coA h ha).1).comp (f:=fun (t:E × ℂ)=>t.1) (x:=((0:E),z)) p
 have c:=((coA h ha).2).comp (f:=fun (t:E × ℂ)=>t.1) (x:=((0:E),z)) p
 exact ((((y.fun_pow 3).fun_sub (a.fun_mul (y.fun_pow 2))).fun_add y.div_const).fun_sub c).continuousAt
lemma lineE(z:ℂ):Graph.line z (0:E)=0:=by apply Prod.ext <;> simp[Graph.line]
lemma lineA(z:ℂ):AnalyticAt ℂ (Graph.line z) 0:=analyticAt_fst.prod (analyticAt_fst.fun_mul (analyticAt_const.fun_add analyticAt_snd))
lemma chartA{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):AnalyticAt ℂ (Graph.form (monic h ha) z) 0:=by
 have y:AnalyticAt ℂ (fun w:E=>z+w.2) 0:=analyticAt_const.fun_add analyticAt_snd
 have a:=(lineE z ▸ (coA h ha).1).comp (f:=Graph.line z) (x:=0) (lineA z)
 have c:=(lineE z ▸ (coA h ha).2).comp (f:=Graph.line z) (x:=0) (lineA z)
 exact (((y.fun_pow 3).fun_sub (a.fun_mul (y.fun_pow 2))).fun_add y.div_const).fun_sub c
lemma grad{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):IFT.B (Graph.form (monic h ha) z)=3*z^2+1/2:=by
 let path:=fun t:ℂ=>((0:ℂ),t)
 have pd:HasDerivAt path (0,1) 0:=(hasDerivAt_const 0 (0:ℂ)).prodMk (hasDerivAt_id' _)
 have der:HasDerivAt (fun t=>Graph.form (monic h ha) z (0,t)) (IFT.B (Graph.form (monic h ha) z)) 0:=(chartA h ha z).differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=path) 0 pd
 have e:(fun t:ℂ=>Graph.form (monic h ha) z (0,t))=(fun t=>(z+t)^3+(z+t)/2):=by
   funext t;change monic h ha (0,0*(z+t)) (z+t)=_;rw[zero_mul];exact line0 h ha _
 rw[e] at der
 have id:HasDerivAt (fun t:ℂ=>z+t) 1 0:=(hasDerivAt_id' _).const_add _
 have alt:HasDerivAt (fun t:ℂ=>(z+t)^3+(z+t)/2) (3*z^2+1/2) 0:=by apply ((id.fun_pow 3).fun_add (id.div_const 2)).congr_deriv;ring
 exact der.unique alt
lemma parameters{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),K a (raw h ha p).1=p.1^2 ∧ mix a (raw h ha p).1≠0 ∧ IsUnit (S ha (raw h ha p)) ∧
 g h ha p≠0 ∧ src ha (raw h ha p)=p.2*g h ha p+p.1^2*l h ha p:=by
 have rt:Tendsto (raw h ha) (𝓝 0) (𝓝 0):=by simpa only[raw0] using (rawA h ha).continuousAt.tendsto
 have q:Tendsto (fun p:E=>p.1^2) (𝓝 0) (𝓝 0):=sq0 ▸ sqA.continuousAt.tendsto
 have cn:Cp h ha 0≠0:=C0 h ha ▸ cn h
 filter_upwards[q.eventually (true_pole h ha),q.eventually (tvE h ha),rt.eventually (sform ha),rt.eventually (good ha),(cA h ha).continuousAt.tendsto.eventually_ne cn,
  (gA' h ha).continuousAt.tendsto.eventually_ne (g0 h ha ▸ one_ne_zero)] with p k te se un c gnn
 refine ⟨k.1,c,un,gnn,?_⟩;rw[se];change p.2*g h ha p+tt h ha (p.1^2)*hm ha _=_
 rw[te];unfold l Tc;ring
lemma full_source{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),p.1≠0 →
 ev ha (raw h ha p)=p.1^3*g h ha p*monic h ha p (p.2/p.1):=by
 filter_upwards[parameters h ha] with p v q
 unfold ev beta;rw[v.1,v.2.2.2.2];unfold monic ca cc j
 change (p.2^2+p.1^2/2)*(p.2*g h ha p+p.1^2*l h ha p)-(p.1^2)^2/(2*Cp h ha p)*Double.Jsrc ha (raw h ha p)=_
 field_simp[q,v.2.2.2.1] <;> ring
end AdS4CFT3.Planar.Hydro.Sound.Iso
