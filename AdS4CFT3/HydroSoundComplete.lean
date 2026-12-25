import AdS4CFT3.HydroSoundIsolationData
import AdS4CFT3.HydroRootIsolation
/-! # Exhaustive low-frequency sound classification, without a power-law ansatz
First bound every possible s/q by the monic varying-coefficient cubic.
Subsequential compactness and the three simple limiting directions give
exactly the two physical sound branches and one identically zero Darboux
representative. The latter does not produce an additional incoming wave. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 655000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound.Iso
open Variation
def bPhys{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(q:ℂ):=α+eta h ha ac q
def bFake{a:ℝ}(h:0<a)(ha:a<3)(q:ℂ):= -q^3/(2*mix a (tt h ha (q^2)))
lemma physLimit{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):Tendsto (bPhys h ha ac) (𝓝 0) (𝓝 α):=by
 have t:Tendsto (eta h ha ac) (𝓝 0) (𝓝 0):=by simpa only[eta0] using (etaA h ha ac).continuousAt.tendsto
 change Tendsto (fun q:ℂ=>α+eta h ha ac q) (𝓝 0) (𝓝 α)
 simpa only[add_zero] using t.const_add α
lemma fakeLimit{a:ℝ}(h:0<a)(ha:a<3):Tendsto (bFake h ha) (𝓝 0) (𝓝 0):=by
 have sq:AnalyticAt ℂ (fun q:ℂ=>q^2) 0:=analyticAt_id.fun_pow 2
 have ta:AnalyticAt ℂ (fun q:ℂ=>tt h ha (q^2)) 0:=by
   have at0:AnalyticAt ℂ (tt h ha) ((0:ℂ)^2):=by rw[zero_pow (by decide:2≠0)];exact tA h ha
   exact at0.comp (f:=fun q:ℂ=>q^2) (x:=0) sq
 have ca:AnalyticAt ℂ (fun q:ℂ=>c0 a+tt h ha (q^2)) 0:=(show AnalyticAt ℂ (fun _:ℂ=>c0 a) 0 from analyticAt_const).fun_add ta
 have dn:2*(c0 a+tt h ha ((0:ℂ)^2))≠0:=by simp[tzero,cn h]
 have denominator:AnalyticAt ℂ (fun q:ℂ=>(2:ℂ)*(c0 a+tt h ha (q^2))) 0:=(show AnalyticAt ℂ (fun _:ℂ=>(2:ℂ)) 0 from analyticAt_const).fun_mul ca
 have num:AnalyticAt ℂ (fun q:ℂ=> -q^3) 0:=(show AnalyticAt ℂ (fun q:ℂ=>q^3) 0 from analyticAt_id.fun_pow 3).neg
 have d:AnalyticAt ℂ (fun q:ℂ=> -q^3/(2*(c0 a+tt h ha (q^2)))) 0:=num.fun_div denominator dn
 change Tendsto (fun q:ℂ=> -q^3/(2*(c0 a+tt h ha (q^2)))) (𝓝 0) (𝓝 0)
 simpa only[zero_pow (by decide:3≠0),neg_zero,zero_div] using d.continuousAt.tendsto
lemma nearSmall{a:ℝ}(ha:a<3):∀ᶠp in 𝓝 (0:E),2*‖p.2‖<ComplexMode.slope a:=by
 have t:ContinuousAt (fun p:E=>2*‖p.2‖) 0:=continuousAt_const.mul continuousAt_snd.norm
 exact t.tendsto.eventually_lt_const (by change 2*‖(0:ℂ)‖<_;rw[norm_zero,mul_zero];exact ComplexMode.slope_pos ha)
theorem artifact{a:ℝ}(h:0<a)(ha:a<3):∀ᶠq in 𝓝 (0:ℂ),let p:=raw h ha (Graph.ray (bFake h ha) q)
 ev ha p=0 ∧ ∀u∈Icc (0:ℝ) 1,W ha p u=0:=by
 have t:=Graph.rayT (fakeLimit h ha)
 filter_upwards[t.eventually (parameters h ha),t.eventually (nearSmall ha)] with q v sm
 let p:=raw h ha (Graph.ray (bFake h ha) q)
 have e:p.2= -beta a p:=by
   unfold beta;change q*(-q^3/(2*mix a (tt h ha (q^2))))= -(K a p.1^2/(2*mix a p.1))
   have k:K a p.1=q^2:=v.1;rw[k];change q*(-q^3/(2*mix a p.1))= -( (q^2)^2/(2*mix a p.1));ring
 have m:=Special.null_polar h ha v.2.2.1 v.2.1 e sm;exact ⟨m.2,m.1⟩
lemma detZero{a:ℝ}(h:0<a)(ha:a<3){b:ℂ→ℂ}{z:ℂ}(bt:Tendsto b (𝓝 0) (𝓝 z))
 (ez:∀ᶠq in 𝓝 (0:ℂ),ev ha (raw h ha (Graph.ray b q))=0):
 ∀ᶠq in 𝓝 (0:ℂ),q≠0 → monic h ha (Graph.ray b q) (b q)=0:=by
 have t:=Graph.rayT bt
 filter_upwards[t.eventually (full_source h ha),t.eventually (parameters h ha),ez] with q f v z n
 have e:=f n;rw[z] at e
 have slope:(Graph.ray b q).2/(Graph.ray b q).1=b q:=by change q*b q/q=b q;field_simp[n]
 rw[slope] at e;exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (pow_ne_zero 3 n) v.2.2.2.1)
lemma onShell{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):
 ∀ᶠw in 𝓝 ((0,α):E),monic h ha (Graph.graph w) w.2=0 → w.1≠0 → w.2=bPhys h ha ac w.1:=by
 have e:3*α^2+1/2= -(1:ℂ):=by linear_combination (norm:=ring) 3*ac
 have n:IFT.B (Graph.form (monic h ha) α)≠0:=by rw[grad,e];norm_num
 have z:monic h ha 0 α=0:=by rw[line0];linear_combination (norm:=ring) α*ac
 have e:∀ᶠq in 𝓝 (0:ℂ),ev ha (raw h ha (Graph.ray (bPhys h ha ac) q))=0:=(actual_zero h ha ac).mono (fun _ m=>m.2.1)
 exact Graph.unique (chartA h ha α) n z (physLimit h ha ac) (detZero h ha (physLimit h ha ac) e)
lemma fakeShell{a:ℝ}(h:0<a)(ha:a<3):
 ∀ᶠw in 𝓝 ((0,0):E),monic h ha (Graph.graph w) w.2=0 → w.1≠0 → w.2=bFake h ha w.1:=by
 have n:IFT.B (Graph.form (monic h ha) 0)≠0:=by rw[grad];norm_num
 have z:monic h ha 0 0=0:=by rw[line0];norm_num
 exact Graph.unique (chartA h ha 0) n z (fakeLimit h ha) (detZero h ha (fakeLimit h ha) ((artifact h ha).mono (fun _ m=>m.1)))
def bad{a:ℝ}(h:0<a)(ha:a<3)(p:E):Prop:=p.1≠0 ∧ ev ha (raw h ha p)=0 ∧ p.2≠root h ha acoustic_pair.1 p.1 ∧ p.2≠root h ha acoustic_pair.2 p.1 ∧ p.2≠p.1*bFake h ha p.1
lemma monoZero{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),bad h ha p → monic h ha p (Isolate.slope p)=0:=by
 filter_upwards[parameters h ha,full_source h ha] with p u e b
 have r:=e b.1;rw[b.2.1] at r;exact (mul_eq_zero.mp r.symm).resolve_left (mul_ne_zero (pow_ne_zero 3 b.1) u.2.2.2.1)
lemma bound{a:ℝ}(h:0<a)(ha:a<3):∃R:ℝ,∀ᶠp in 𝓝 (0:E),bad h ha p → ‖Isolate.slope p‖≤R:=by
 let r:=fun p:E=>max 1 (‖ca h ha p‖+‖(-(1/2):ℂ)‖+‖cc h ha p‖)
 have rc:ContinuousAt r 0:=continuousAt_const.max (((coA h ha).1.continuousAt.norm.add continuousAt_const).add (coA h ha).2.continuousAt.norm)
 refine ⟨r 0+1,?_⟩;filter_upwards[monoZero h ha,rc.tendsto.eventually_lt_const (show r 0<r 0+1 by linarith)] with p d u b
 have e:=d b;unfold monic at e
 have poly:(Isolate.slope p)^3=ca h ha p*(Isolate.slope p)^2+(-(1/2):ℂ)*Isolate.slope p+cc h ha p:=by linear_combination (norm:=ring) e
 exact (Isolate.cubic poly).trans u.le
theorem exhausted{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),p.1≠0 → ev ha (raw h ha p)=0 →
 p.2=root h ha acoustic_pair.1 p.1 ∨ p.2=root h ha acoustic_pair.2 p.1 ∨ p.2=p.1*bFake h ha p.1:=by
 obtain ⟨R,b⟩:=bound h ha
 have loc(z:ℂ)(ez:monic h ha 0 z=0):∀ᶠw in 𝓝 ((0,z):E),¬bad h ha (Isolate.rebuild w):=by
   rw[seed] at ez;have eq:z=0 ∨ z=speed ∨ z= -speed:=by
     rcases mul_eq_zero.mp ez with l|r
     · rcases mul_eq_zero.mp l with v|v;exact Or.inl v;exact Or.inr (Or.inl (sub_eq_zero.mp v))
     · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left r))
   have source:∀ᶠw in 𝓝 ((0,z):E),bad h ha (Graph.graph w) → monic h ha (Graph.graph w) w.2=0:=by
     filter_upwards[(Graph.graphT z).eventually (monoZero h ha)] with w v n
     have s:Isolate.slope (Graph.graph w)=w.2:=by change w.1*w.2/w.1=w.2;field_simp[(show w.1≠0 from n.1)]
     simpa only[s] using v n
   rcases eq with rfl|rfl|rfl
   · filter_upwards[source,fakeShell h ha] with w c r n
     apply n.2.2.2.2;exact congrArg (w.1*·) (r (c n) n.1)
   · filter_upwards[source,onShell h ha acoustic_pair.1] with w c r n
     apply n.2.2.1;exact congrArg (w.1*·) (r (c n) n.1)
   · filter_upwards[source,onShell h ha acoustic_pair.2] with w c r n
     apply n.2.2.2.1;exact congrArg (w.1*·) (r (c n) n.1)
 have no:=Isolate.cover b (monoZero h ha) (mc h ha) loc (Filter.Eventually.of_forall (fun _ v=>v.1))
 filter_upwards[no] with p n q e;by_contra fail
 push_neg at fail;exact n ⟨q,e,fail⟩
theorem no_extra_mode{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),p.1≠0 → ev ha (raw h ha p)=0 →
 (∃u∈Icc (0:ℝ) 1,W ha (raw h ha p) u≠0) → p.2=root h ha acoustic_pair.1 p.1 ∨ p.2=root h ha acoustic_pair.2 p.1:=by
 have q:Tendsto (fun p:E=>p.1) (𝓝 0) (𝓝 (0:ℂ)):=continuous_fst.continuousAt.tendsto
 filter_upwards[exhausted h ha,q.eventually (artifact h ha)] with p z fake n e notNull
 rcases z n e with pl|mi|sp;exact Or.inl pl;exact Or.inr mi
 have eq:p=Graph.ray (bFake h ha) p.1:=Prod.ext (by rfl) sp
 obtain ⟨u,hu,nn⟩:=notNull;exfalso;apply nn
 exact (congrArg (fun w=>W ha (raw h ha w) u) eq).trans (fake.2 u hu)
end AdS4CFT3.Planar.Hydro.Sound.Iso
