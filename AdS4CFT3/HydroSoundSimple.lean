import AdS4CFT3.HydroSoundResidueData
/-! # Simplicity in actual frequency, not just in a rescaled direction
At fixed nonzero physical momentum q the exact polar source is analytically
simple in s.  Its independent spectator has a nonvanishing source.  The
normal response and the bounded ingoing horizon value are both nonzero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 625000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound
def atFreq(α q s:ℂ):E:=(q,s/q-α)
def pq{a:ℝ}(h:0<a)(ha:a<3)(q s:ℂ):E:=(Variation.tt h ha (q^2),s)
lemma atFreqE{α q:ℂ}{v:E}(vx:v.1=q)(qn:q≠0):atFreq α q (q*zed α v)=v:=by
 unfold atFreq zed;apply Prod.ext vx.symm;dsimp only;field_simp[qn] <;> ring
lemma argfreq{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ){q:ℂ}(qn:q≠0)(s:ℂ):arg h ha α (atFreq α q s)=pq h ha q s:=by
 unfold arg atFreq pq zed;apply Prod.ext
 · rfl
 · dsimp only;field_simp[qn] <;> ring
lemma qchart{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):∀ᶠv in 𝓝 (0:E),v.1≠0→
 HasDerivAt (fun s=>ev ha (pq h ha v.1 s)) (v.1^2*vert h ha α v) (v.1*zed α v):=by
 have ch:∀ᶠv in 𝓝 (0:E),ev ha (arg h ha α v)=v.1^3*D h ha α v:=(chart h ha α).mono (fun _ e=>e.2.2.2)
 filter_upwards[ch.eventually_nhds,(DA h ha α).eventually_analyticAt] with v near an qn
 let q:=v.1;let s0:=q*zed α v
 have atp:atFreq α q s0=v:=atFreqE rfl qn
 have fd:HasDerivAt (atFreq α q) ((0,1/q):E) s0:=(hasDerivAt_const _ _).prodMk (((hasDerivAt_id' _).div_const q).sub_const α)
 have td:Tendsto (atFreq α q) (𝓝 s0) (𝓝 v):=by simpa only[atp] using fd.continuousAt.tendsto
 have composed:=((an.differentiableAt.hasFDerivAt:HasFDerivAt (D h ha α) _ v))
 rw[←atp] at composed
 have raw:HasDerivAt (fun s=>q^3*D h ha α (atFreq α q s)) (q^3*fderiv ℂ (D h ha α) (atFreq α q s0) (0,1/q)) s0:=
   (composed.comp_hasDerivAt (f:=atFreq α q) s0 fd).const_mul _
 have rr:HasDerivAt (fun s=>q^3*D h ha α (atFreq α q s)) (q^2*vert h ha α v) s0:=by
   apply raw.congr_deriv;rw[atp];change q^3*_ = q^2*vert h ha α v
   have scaling:((0,1/q):E)=(1/q) • ((0,1):E):=by apply Prod.ext <;> simp
   rw[scaling,map_smul];change q^3*((1/q)*vert h ha α v)=_;field_simp[qn] <;> ring
 apply rr.congr_of_eventuallyEq
 filter_upwards[td.eventually near] with s sv
 change ev ha (pq h ha q s)=q^3*D h ha α (atFreq α q s)
 rw[←argfreq h ha α qn s];exact sv
def dz{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(q:ℂ):=vert h ha α (q,eta h ha ac q)
theorem physical_acoustic_mode{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):
 ∀ᶠq in 𝓝[≠](0:ℂ),let p:=point h ha ac q
 K a p.1=q^2 ∧ mix a p.1≠0 ∧ mix a (Double.other a p).1≠0 ∧
 IsUnit (S ha p) ∧ IsUnit (S ha (Double.other a p)) ∧
 ev ha p=0 ∧ W ha p 0≠0 ∧ W ha p 1≠0 ∧ ev ha (Double.other a p)≠0 ∧ dz h ha ac q≠0 ∧
 HasDerivAt (fun s=>ev ha (pq h ha q s)) (q^2*dz h ha ac q) (root h ha ac q) ∧
 mix a p.1/K a p.1*phi ha p 0+deriv (phi ha p) 0=0:=by
 have t:=coreT h ha ac
 filter_upwards[(t.eventually (chart_nonzero h ha ac)).filter_mono nhdsWithin_le_nhds,
  (t.eventually (trace_factorization h ha ac)).filter_mono nhdsWithin_le_nhds,
  (t.eventually (qchart h ha α)).filter_mono nhdsWithin_le_nhds,(actual_zero h ha ac).filter_mono nhdsWithin_le_nhds,
  (t.eventually (chart h ha α)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with q nz tr dif ev0 ch qr
 have qn:q≠0:=qr
 let p:=point h ha ac q
 have tcp:mix a p.1≠0:=nz.2.2.2.2.1
 have tcm:mix a (Double.other a p).1= -(q^2*Tc h ha (q,eta h ha ac q)):=(Double.othermix a p).trans (congrArg Neg.neg ch.2.1)
 have mo:mix a (Double.other a p).1≠0:=tcm ▸ neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 qn) nz.2.2.2.2.2.1)
 obtain ⟨n,l,ss⟩:=tr qn
 refine ⟨ev0.1,tcp,mo,nz.2.2.2.2.2.2.1,nz.2.2.2.2.2.2.2,ev0.2.1,n ▸ mul_ne_zero qn nz.1,l ▸ mul_ne_zero qn nz.2.1,
  ss ▸ mul_ne_zero (pow_ne_zero 2 qn) nz.2.2.1,nz.2.2.2.1,dif qn,?_⟩
 exact (physical_robin h ha ev0.2.2 tcp (ev0.1 ▸ pow_ne_zero 2 qn)).2.trans ev0.2.1
end AdS4CFT3.Planar.Hydro.Sound
