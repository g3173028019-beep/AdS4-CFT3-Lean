import AdS4CFT3.HydroChargePole
/-! # Excluding collision with sound and taking the true frequency derivative
The sound-channel Robin source, scaled by q⁴ on the diffusive regime,
has a nonzero limit. The charge source has true s-derivative q² ∂yF,
nonzero at all sufficiently small nonzero momentum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 590000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Charge
open Sound Variation
def UH{a:ℝ}(h:0<a)(ha:a<3)(w:E):=y a w*gm ha (plus h ha w)+tau h ha w*hm ha (plus h ha w)
def otherF{a:ℝ}(h:0<a)(ha:a<3)(w:E):=(w.1*(y a w)^2+1/2)*UH h ha w-Double.Jsrc ha (plus h ha w)/(2*mix a (plus h ha w).1)
lemma otherA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (otherF h ha) 0:=by
 have p:=pA h ha
 have g:=((pLine h ha 0 ▸ gA ha)).comp (f:=plus h ha) (x:=0) p
 have m:=((pLine h ha 0 ▸ hA ha)).comp (f:=plus h ha) (x:=0) p
 have j:=((pLine h ha 0 ▸ Double.normalA ha (Sunit0 ha))).comp (f:=plus h ha) (x:=0) p
 have dn:2*mix a (plus h ha 0).1≠0:=by change 2*mix a (plus h ha (0,0)).1≠0;rw[pLine];simp[mix,cn h]
 have H:AnalyticAt ℂ (UH h ha) 0:=((yA a).fun_mul g).fun_add ((ta h ha).fun_mul m)
 exact (((analyticAt_fst.fun_mul ((yA a).fun_pow 2)).fun_add analyticAt_const).fun_mul H).fun_sub
   (j.fun_div (analyticAt_const.fun_mul (analyticAt_const.fun_add (analyticAt_fst.comp p))) dn)
lemma other0{a:ℝ}(h:0<a)(ha:a<3):otherF h ha 0= -(dc a:ℂ)/2:=by
 unfold otherF UH;rw[show (0:E)=(0,0) from rfl,pLine,tLine,Double.J0,gm0,hm0 h ha]
 change (0*(-(dc a:ℂ)+0)^2+1/2)*((-(dc a:ℂ)+0)*1+(DC.b a:ℂ)*h0 a)-1/(2*(c0 a+0))=_
 unfold DC.b h0 c0;push_cast;field_simp[Complex.ofReal_ne_zero.mpr h.ne',show 1+(a:ℂ)≠0 by exact_mod_cast (show 1+a≠0 by positivity)] <;> ring
lemma second_source{a:ℝ}(h:0<a)(ha:a<3):∀ᶠw in 𝓝 (0:E),ev ha (plus h ha w)=w.1^2*otherF h ha w ∧ otherF h ha w≠0:=by
 have pt:Tendsto (plus h ha) (𝓝 0) (𝓝 0):=by simpa only[show (0:E)=(0,0) from rfl,pLine] using (pA h ha).continuousAt.tendsto
 have nn:otherF h ha 0≠0:=other0 h ha ▸ div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (dcp h).ne')) (by norm_num)
 filter_upwards[base h ha,pt.eventually (sform ha),continuous_fst.continuousAt.tendsto.eventually (tvE h ha),(otherA h ha).continuousAt.tendsto.eventually_ne nn] with w b se te z
 have sh:src ha (plus h ha w)=w.1*UH h ha w:=by rw[se];change w.1*y a w*gm ha _+tt h ha w.1*hm ha _=_;rw[te];unfold UH tau;ring
 refine ⟨?_,z⟩;unfold ev beta otherF;rw[b.1,sh];change ((w.1*y a w)^2+w.1/2)*(w.1*UH h ha w)-_=_
 ring
def atS(a:ℝ)(x s:ℂ):E:=(x,s/x+(dc a:ℂ))
lemma atpoint{a:ℝ}{w:E}(n:w.1≠0):atS a w.1 (w.1*y a w)=w:=by
 unfold atS y;apply Prod.ext
 · rfl
 · dsimp only;field_simp[n] <;> ring
lemma atMode{a:ℝ}(h:0<a)(ha:a<3){w:E}(n:w.1≠0)(s:ℂ):minus h ha (atS a w.1 s)=Double.freq (minus h ha w) s:=by
 unfold minus plus atS Double.freq Double.other y;apply Prod.ext
 · rfl
 · dsimp only;field_simp[n] <;> ring
lemma verticalD{a:ℝ}(h:0<a)(ha:a<3):∀ᶠw in 𝓝 (0:E),w.1≠0 →
 HasDerivAt (fun s=>ev ha (Double.freq (minus h ha w) s)) (w.1*vertical h ha w) (minus h ha w).2:=by
 filter_upwards[(traces h ha).eventually_nhds,(fullA h ha).eventually_analyticAt] with w near an xn
 let x:=w.1;let s0:=x*y a w
 have atp:atS a x s0=w:=atpoint xn
 have fd:HasDerivAt (atS a x) ((0,1/x):E) s0:=(hasDerivAt_const _ _).prodMk (((hasDerivAt_id' _).div_const x).add_const (dc a:ℂ))
 have t:Tendsto (atS a x) (𝓝 s0) (𝓝 w):=by simpa only[atp] using fd.continuousAt.tendsto
 have df:HasFDerivAt (F h ha) (fderiv ℂ (F h ha) w) w:=an.differentiableAt.hasFDerivAt
 rw[←atp] at df
 have raw:HasDerivAt (fun s=>x^2*F h ha (atS a x s)) (x^2*fderiv ℂ (F h ha) (atS a x s0) (0,1/x)) s0:=(df.comp_hasDerivAt (f:=atS a x) s0 fd).const_mul _
 have mid:HasDerivAt (fun s=>x^2*F h ha (atS a x s)) (x*vertical h ha w) s0:=by
   apply raw.congr_deriv;rw[atp]
   have eq:((0,1/x):E)=(1/x) • ((0,1):E):=by apply Prod.ext <;> simp
   rw[eq,map_smul];change x^2*((1/x)*vertical h ha w)=_;field_simp[xn] <;> ring
 apply mid.congr_of_eventuallyEq
 filter_upwards[t.eventually near] with s eq;rw[←atMode h ha xn s];exact (eq xn).1
end AdS4CFT3.Planar.Hydro.Charge
