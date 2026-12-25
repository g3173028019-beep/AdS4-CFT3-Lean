import AdS4CFT3.PlanarCyclotronPoleGerm
import Mathlib.Analysis.Meromorphic.Order
/-! # Meromorphic order, non-cancellation and residue of the circular channel -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon.Cyclotron.Pole
open Complex Filter Set
open scoped Topology
def residue {b:ℂ}{A:ℂ→ℂ}(p:Branch b A)(l:ℂ):=N b A l (p.root l)/(1-l*deriv (K b A) (p.root l))
lemma nAna {A:ℂ→ℂ}{w:ℂ}(a:AnalyticAt ℂ A w)(b l:ℂ):AnalyticAt ℂ (N b A l) w:=by
  unfold N;exact (analyticAt_const.fun_add (analyticAt_id.fun_mul a)).fun_add (analyticAt_const.fun_mul analyticAt_id)
lemma dAna {A:ℂ→ℂ}{b w:ℂ}(a:AnalyticAt ℂ (K b A) w)(l:ℂ):AnalyticAt ℂ (D b A l) w:=by
  unfold D;exact analyticAt_id.fun_sub (analyticAt_const.fun_mul a)
lemma derD{A:ℂ→ℂ}{b w:ℂ}(a:AnalyticAt ℂ (K b A) w)(l:ℂ):HasDerivAt (D b A l) (1-l*deriv (K b A) w) w:=by
  exact (hasDerivAt_id' w).fun_sub (a.differentiableAt.hasDerivAt.const_mul l)
lemma ingredients {A:ℂ→ℂ}(a:AnalyticAt ℂ A 0){b:ℂ}(p:Branch b A):
    Tendsto (fun l:ℂ=>N b A l (p.root l)) (𝓝 0) (𝓝 (I*b)) ∧
    Tendsto (fun l:ℂ=>1-l*deriv (K b A) (p.root l)) (𝓝 0) (𝓝 1):=by
  have r:=root_limit p
  have y:=(r.mul (a.continuousAt.tendsto.comp r)).const_add (I*b)
  have l:Tendsto (fun x:ℂ=>x) (𝓝 0) (𝓝 0):=tendsto_id
  have z:=l.const_mul I
  have q:=y.add (z.mul r)
  have k:=(kAna a b).deriv.continuousAt.tendsto.comp r
  exact ⟨by unfold N;simpa only [Function.comp_def,zero_mul,mul_zero,add_zero] using q,by simpa only [Function.comp_def,Pi.sub_def,id_eq,zero_mul,sub_zero] using (tendsto_const_nhds (x:=(1:ℂ))).sub (l.mul k)⟩
theorem actual_order {A:ℂ→ℂ}(a:AnalyticAt ℂ A 0){b:ℂ}(bn:b≠0)(p:Branch b A):
    ∀ᶠ l:ℂ in 𝓝 0,
      MeromorphicAt (response b A l) (p.root l) ∧ meromorphicOrderAt (response b A l) (p.root l)=(-1:WithTop ℤ) ∧
      residue p l≠0 ∧ Tendsto (fun z:ℂ=>(z-p.root l)*response b A l z) (𝓝[≠] (p.root l)) (𝓝 (residue p l)):=by
  have r:=root_limit p
  obtain ⟨num,den⟩:=ingredients a p
  filter_upwards [zero_source a bn p,num.eventually_ne (mul_ne_zero I_ne_zero bn),den.eventually_ne one_ne_zero,r a.eventually_analyticAt,r (kAna a b).eventually_analyticAt] with l eq nn dn za zk
  have da:=dAna zk l;have na:=nAna za b l
  have d:=derD zk l
  have n0:analyticOrderAt (N b A l) (p.root l)=0:=na.analyticOrderAt_eq_zero.mpr nn
  have d1:analyticOrderAt (D b A l) (p.root l)=1:=da.analyticOrderAt_eq_one_of_zero_deriv_ne_zero eq (d.deriv▸dn)
  refine ⟨na.meromorphicAt.fun_div da.meromorphicAt,?_,div_ne_zero nn dn,punctured_residue d dn eq na.continuousAt⟩
  change meromorphicOrderAt (N b A l/D b A l) (p.root l)=_
  rw [meromorphicOrderAt_div na.meromorphicAt da.meromorphicAt,na.meromorphicOrderAt_eq,da.meromorphicOrderAt_eq,n0,d1];norm_num
theorem residue_limit {A:ℂ→ℂ}(a:AnalyticAt ℂ A 0){b:ℂ}(p:Branch b A):Tendsto (residue p) (𝓝 0) (𝓝 (I*b)):=by
  obtain ⟨n,d⟩:=ingredients a p
  unfold residue;simpa only [Pi.div_def,div_one] using n.div d one_ne_zero
end AdS4CFT3.Planar.Dyon.Cyclotron.Pole
