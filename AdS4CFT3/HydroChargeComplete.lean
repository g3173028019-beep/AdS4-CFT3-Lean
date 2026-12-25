import AdS4CFT3.HydroChargeIsolatedArcs
import AdS4CFT3.HydroRootIsolation
/-! # Uniform completeness in the complementary RN polar channel
All low-frequency zeros at sufficiently small nonzero physical momentum are
accounted for, even without presupposing analytic, Puiseux, or power-law
branches. The second zero is the identically null Darboux representative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 525000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Charge.Iso
open Sound
def bad{a:ℝ}(h:0<a)(ha:a<3)(p:E):Prop:=p.1≠0 ∧ ev ha (mm h ha p)=0 ∧ p.2≠p.1*phys h ha p.1 ∧ p.2≠p.1*fake h ha p.1
lemma Hzero{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),bad h ha p → H h ha p (Isolate.slope p)=0:=by
 filter_upwards[mode_source h ha,realparams h ha] with p re pa br
 have f:=re br.1;rw[br.2.1] at f
 exact (mul_eq_zero.mp f.symm).resolve_left (mul_ne_zero (pow_ne_zero 2 br.1) pa.2.2.2.1)
lemma uniform{a:ℝ}(h:0<a)(ha:a<3):∃R:ℝ,∀ᶠp in 𝓝 (0:E),bad h ha p → ‖Isolate.slope p‖≤R:=by
 let b:=fun p:E=>max 1 (‖coeffA h ha p‖+‖coeffB h ha p‖)
 have c:ContinuousAt b 0:=continuousAt_const.max ((coA h ha).1.continuousAt.norm.add (coA h ha).2.continuousAt.norm)
 refine ⟨b 0+1,?_⟩;filter_upwards[Hzero h ha,c.tendsto.eventually_lt_const (show b 0<b 0+1 by linarith)] with p z cb m
 have r:=z m;unfold H at r
 have root:(Isolate.slope p)^2=coeffA h ha p*Isolate.slope p+coeffB h ha p:=by linear_combination (norm:=ring) r
 exact (Isolate.quadratic root).trans cb.le
theorem exhausted{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),p.1≠0 → ev ha (mm h ha p)=0 →
 p.2=rate h ha p.1 ∨ p.2=p.1*fake h ha p.1:=by
 obtain ⟨R,b⟩:=uniform h ha
 have loc(z:ℂ)(hz:H h ha 0 z=0):∀ᶠw in 𝓝 ((0,z):E),¬bad h ha (Isolate.rebuild w):=by
   filter_upwards[only_direction h ha hz,(Graph.graphT z).eventually (Hzero h ha)] with w choice Hnull br
   have f:=Hnull br
   have n:w.1≠0:=br.1
   have sl:Isolate.slope (Graph.graph w)=w.2:=by change w.1*w.2/w.1=w.2;field_simp[n]
   rw[sl] at f;rcases choice f n with l|r
   · apply br.2.2.1;exact congrArg (w.1*·) l
   · apply br.2.2.2;exact congrArg (w.1*·) r
 have no:=Isolate.cover b (Hzero h ha) (fun z=>(hA h ha z).continuousAt) loc (Filter.Eventually.of_forall (fun _ v=>v.1))
 filter_upwards[no] with p n k z
 by_cases b:p.2=p.1*phys h ha p.1
 · exact Or.inl b
 · exact Or.inr (by by_contra f;exact n ⟨k,z,b,f⟩)
theorem no_extra_mode{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),p.1≠0 → ev ha (mm h ha p)=0 →
 (∃u∈Icc (0:ℝ) 1,W ha (mm h ha p) u≠0) → p.2=rate h ha p.1:=by
 have ft:Tendsto (fun p:E=>p.1) (𝓝 0) (𝓝 (0:ℂ)):=continuous_fst.continuousAt.tendsto
 filter_upwards[exhausted h ha,ft.eventually (artifact h ha)] with p e f pn z non
 rcases e pn z with yes|sp;exact yes
 have eq:p=Graph.ray (fake h ha) p.1:=Prod.ext (by rfl) sp
 obtain ⟨u,hu,n⟩:=non;exfalso;apply n
 have l:W ha (mm h ha (Graph.ray (fake h ha) p.1)) u=0:=(f pn).2 u hu
 exact congrArg (fun w=>W ha (mm h ha w) u) eq |>.trans l
end AdS4CFT3.Planar.Hydro.Charge.Iso
