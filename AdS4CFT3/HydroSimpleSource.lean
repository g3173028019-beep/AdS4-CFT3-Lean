import AdS4CFT3.HydroPartnerTrace
import AdS4CFT3.HydroDrivenFields
/-! # Actual simple-frequency shear pole and a regular complementary channel
The vertical frequency derivative of the genuine UV source is nonzero all
along the local pole. The punctured collar consists of genuinely admissible
two-source solutions; the second master trace cannot contribute a pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Double
open Axial
def freq(p:E)(s:ℂ):E:=(p.1,s)
def grad{a:ℝ}(ha:a<3)(p:E):ℂ:=fderiv ℂ (src ha) p (0,1)
def R{a:ℝ}(ha:a<3)(p:E):=Jsrc ha p/src ha p
lemma fe(p:E):freq p p.2=p:=rfl
lemma fv(p:E):HasDerivAt (freq p) (0,1) p.2:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
lemma ga{a:ℝ}(ha:a<3):AnalyticAt ℂ (grad ha) 0:=((ContinuousLinearMap.apply ℂ ℂ ((0,1):E)).analyticAt _).comp (srcA ha).fderiv
lemma verticalD{a:ℝ}(ha:a<3){p:E}(unit:IsUnit (S ha p)):HasDerivAt (fun s=>src ha (freq p s)) (grad ha p) p.2:=
 (sourceA ha unit).differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=freq p) p.2 (fv p)
lemma grad0{a:ℝ}(h:0<a)(ha:a<3):grad ha 0=1:=by
 have df:=((jd h ha).hasFDerivAt.comp_hasDerivAt (f:=freq 0) (0:ℂ) (fv 0))
 have ds:=sndL.hasFDerivAt.comp_hasDerivAt (f:=fun x=>F ha (freq 0 x)) 0 df
 have dp:HasDerivAt (fun x=>src ha (freq 0 x)) 1 0:=by
   apply ds.congr_deriv;change (jj a ((0,1):E)).2=1;rw[jf];simp
 exact (verticalD ha (Sunit0 ha)).unique dp
lemma J0{a:ℝ}(ha:a<3):Jsrc ha 0=1:=by unfold Jsrc;rw[derivUV0,src0];simp
lemma gapC(a:ℝ):Continuous (gap a):=(nuC a).sub ((nuC a).comp (continuous_const.sub continuous_fst |>.prodMk continuous_snd))
def ok{a:ℝ}(ha:a<3)(p:E):Prop:=IsUnit (S ha p) ∧ IsUnit (S ha (other a p)) ∧
 src ha (other a p)≠0 ∧ grad ha p≠0 ∧ gap a p≠0 ∧ nu a p≠0 ∧ Jsrc ha p≠0
lemma collar{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),ok ha p:=by
 have sc:ContinuousAt (fun p=>src ha (other a p)) 0:=(sourceA ha (complementary_unit h ha)).continuousAt.comp (f:=other a) (x:=0) (opA a 0).continuousAt
 have sp:src ha (other a 0)≠0:=(spectator h ha).2.2
 filter_upwards[both h ha,sc.tendsto.eventually_ne sp,(ga ha).continuousAt.tendsto.eventually_ne (by rw[grad0 h ha];exact one_ne_zero),
  (gapC a).continuousAt.tendsto.eventually_ne (by rw[gap0 h];exact nu0 h),(nuC a).continuousAt.tendsto.eventually_ne (nu0 h),
  (normalA ha (Sunit0 ha)).continuousAt.tendsto.eventually_ne (by rw[J0];exact one_ne_zero)] with p uu s g n v j
 exact ⟨uu.1,uu.2,s,g,n,v,j⟩
lemma normalized_source{a:ℝ}(ha:a<3){p:E}(op:ok ha p)(zero:src ha p=0):
 Tendsto (fun s:ℂ=>src ha (freq p s)/(s-p.2)) (𝓝[≠]p.2) (𝓝 (grad ha p)):=by
 have ds:=hasDerivAt_iff_tendsto_slope.mp (verticalD ha op.1)
 apply ds.congr';apply Eventually.of_forall;intro s
 rw[slope_def_module];simp only[fe,zero,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]
lemma regular_frequencies{a:ℝ}(ha:a<3){p:E}(op:ok ha p)(zero:src ha p=0):∀ᶠs:ℂ in 𝓝[≠]p.2,
 IsUnit (S ha (freq p s)) ∧ IsUnit (S ha (other a (freq p s))) ∧ src ha (freq p s)≠0 ∧ src ha (other a (freq p s))≠0:=by
 have fT:Tendsto (freq p) (𝓝 p.2) (𝓝 p):=(fv p).continuousAt.tendsto
 have oT:Tendsto (fun s=>other a (freq p s)) (𝓝 p.2) (𝓝 (other a p)):=(opA a p).continuousAt.tendsto.comp fT
 have nn:∀ᶠs in 𝓝[≠]p.2,src ha (freq p s)/(s-p.2)≠0:=(normalized_source ha op zero).eventually_ne op.2.2.2.1
 have so:=(sourceA ha op.2.1).continuousAt.tendsto.comp oT
 filter_upwards[(fT.eventually (local_unit ha op.1)).filter_mono nhdsWithin_le_nhds,
  (oT.eventually (local_unit ha op.2.1)).filter_mono nhdsWithin_le_nhds,nn,(so.eventually_ne op.2.2.1).filter_mono nhdsWithin_le_nhds] with s u o n z
 exact ⟨u,o,fun x=>n (by rw[x,zero_div]),z⟩
theorem eigen_residues{a:ℝ}(ha:a<3){p:E}(op:ok ha p)(zero:src ha p=0):
 Tendsto (fun s:ℂ=>(s-p.2)*R ha (freq p s)) (𝓝[≠]p.2) (𝓝 (Jsrc ha p/grad ha p)) ∧
 Tendsto (fun s:ℂ=>(s-p.2)*R ha (other a (freq p s))) (𝓝[≠]p.2) (𝓝 0):=by
 have fT:Tendsto (freq p) (𝓝 p.2) (𝓝 p):=(fv p).continuousAt.tendsto
 have oT:Tendsto (fun s=>other a (freq p s)) (𝓝 p.2) (𝓝 (other a p)):=(opA a p).continuousAt.tendsto.comp fT
 constructor
 · have j:=((normalA ha op.1).continuousAt.tendsto.comp fT).mono_left (nhdsWithin_le_nhds (s:=({p.2}ᶜ:Set ℂ)))
   apply (j.div (normalized_source ha op zero) op.2.2.2.1).congr'
   filter_upwards[regular_frequencies ha op zero,self_mem_nhdsWithin (s:=({p.2}ᶜ:Set ℂ))] with s os ne
   change Jsrc ha (freq p s)/(src ha (freq p s)/(s-p.2))=(s-p.2)*R ha (freq p s)
   unfold R;field_simp[os.2.2.1,sub_ne_zero.mpr (show s≠p.2 from ne)]
 · have o:=((normalA ha op.2.1).continuousAt.tendsto.comp oT).div ((sourceA ha op.2.1).continuousAt.tendsto.comp oT) op.2.2.1
   have lc:Tendsto (fun s:ℂ=>s-p.2) (𝓝 p.2) (𝓝 0):=by simpa only[sub_self,id_eq] using (tendsto_id (x:=𝓝 p.2)).sub_const p.2
   simpa only[zero_mul,R,Function.comp_def,Pi.div_apply] using (lc.mul o).mono_left (nhdsWithin_le_nhds (s:=({p.2}ᶜ:Set ℂ)))
end AdS4CFT3.Planar.Hydro.Double
