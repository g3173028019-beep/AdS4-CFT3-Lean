import AdS4CFT3.M2FlavorInsertion
import AdS4CFT3.M2TwoSourceCasimir
/-! # Two-brane flavor interference: a real matrix observable with a true pole
Unlike pure gauge Casimirs, the actual flavor insertion need not vanish where
the oscillatory partition function vanishes. The normalized pole has residue -2
in link-shift units; no value is assigned to the physical normalized ratio there. -/
namespace AdS4CFT3.M2FlavorInterference
noncomputable section
open Filter MeasureTheory Real M2ColorTestAlgebra M2MassiveWick M2FlavorInsertion
open scoped Topology
def Z (d t:ℝ):ℂ:=MassGas.Mixed.fredholm 1 2 d t
def den (d t:ℝ):ℝ:=8*cosh (d/2)*cosh (π*t/2)*sinh d*sinh (π*t)
def f (t d:ℝ):ℝ:=sin (d*t/2)/den d t
lemma dnz {d t:ℝ}(hd:d≠0)(ht:t≠0):den d t≠0:=by
  unfold den;exact mul_ne_zero (mul_ne_zero (by positivity) (sinh_ne_zero.mpr hd)) (sinh_ne_zero.mpr (mul_ne_zero pi_ne_zero ht))
theorem partition {d t:ℝ}(hd:d≠0)(ht:t≠0):Z d t=(f t d:ℝ):=by
  let m:ℝ:= -d/π
  have hm:m≠0:=div_ne_zero (neg_ne_zero.mpr hd) pi_ne_zero
  have eq: -π*m=d:=by unfold m;field_simp
  rw [Z,←eq,←MassGas.Mixed.source_eq (by decide:0<1) 2 m (by simp),MassGas.Double.full_partition hm ht]
  have h:π*m= -d:=by unfold m;field_simp
  rw [eq,h];simp [f,den,neg_mul,neg_div,div_neg]
def ld (s:ℝ):ℝ:=tanh (s/2)/2+cosh s/sinh s
def fp (t s:ℝ):ℝ:=(t/2*cos (s*t/2)-sin (s*t/2)*ld s)/den s t
lemma dd (t:ℝ){d:ℝ}(hd:d≠0):HasDerivAt (fun s=>den s t) (ld d*den d t) d:=by
  have h:=((((hasDerivAt_cosh (d/2)).comp d ((hasDerivAt_id d).div_const 2)).const_mul 8).mul_const (cosh (π*t/2))).mul (hasDerivAt_sinh d)
  convert h.mul_const (sinh (π*t)) using 1 <;>first |rfl|(simp only [ld,den,tanh_eq_sinh_div_cosh,Pi.mul_apply,id_eq,Function.comp_apply];field_simp [(cosh_pos _).ne',sinh_ne_zero.mpr hd] <;>ring)
lemma df {d t:ℝ}(hd:d≠0)(ht:t≠0):HasDerivAt (f t) (fp t d) d:=by
  have h:=((hasDerivAt_sin (d*t/2)).comp d (((hasDerivAt_id d).mul_const t).div_const 2)).div (dd t hd) (dnz hd ht)
  convert h using 1 <;>first |rfl |(simp [fp,id_eq];field_simp [dnz hd ht] <;>ring)
theorem numerator {d t:ℝ}(hd:d≠0)(ht:t≠0):raw d (t:ℂ) (M 2)=((-2*fp t d:ℝ):ℂ):=by
  have r:=raw_deriv d (t:ℂ) (by simp) (1:E 2)
  rw [mul_one] at r
  have h:HasDerivAt (fun s:ℝ=>raw s (t:ℂ) (1:E 2)) ((fp t d:ℝ):ℂ) d:=by
    apply (df hd ht).ofReal_comp.congr_of_eventuallyEq;filter_upwards [eventually_ne_nhds hd] with s hs
    rw [raw_unit];exact partition hs ht
  have e:=r.unique h
  push_cast;linear_combination (-2:ℂ)*e
theorem normalized_value {d t:ℝ}(hd:d≠0)(ht:t≠0)(hs:sin (d*t/2)≠0):
    let hz:Z d t≠0:=by rw [partition hd ht,Complex.ofReal_ne_zero];exact div_ne_zero hs (dnz hd ht)
    correlation d (t:ℂ) hz (M 2)=((tanh (d/2)+2*cosh d/sinh d-t*cos (d*t/2)/sin (d*t/2):ℝ):ℂ):=by
  dsimp only
  change raw d (t:ℂ) (M 2)/Z d t=_
  rw [numerator hd ht,partition hd ht,←Complex.ofReal_div]
  congr 1
  have algebra (s c a b r k D:ℝ)(hs:s≠0)(hb:b≠0)(hD:D≠0):(-2*((k/2*c-s*(r/2+a/b))/D))/(s/D)=r+2*a/b-k*c/s:=by field_simp [hs,hb,hD];ring
  exact algebra _ _ _ _ _ _ _ hs (sinh_ne_zero.mpr hd) (dnz hd ht)
theorem at_zero {d t:ℝ}(hd:d≠0)(ht:t≠0)(hs:sin (d*t/2)=0):
    Z d t=0∧raw d (t:ℂ) (M 2)=((-t*cos (d*t/2)/den d t:ℝ):ℂ)∧raw d (t:ℂ) (M 2)≠0:=by
  have co:cos (d*t/2)≠0:=by intro k;have e:=sin_sq_add_cos_sq (d*t/2);simp [k,hs] at e
  have e:raw d (t:ℂ) (M 2)=((-t*cos (d*t/2)/den d t:ℝ):ℂ):=by rw [numerator hd ht];congr 1;unfold fp;rw [hs];ring
  refine ⟨by simp [partition hd ht,f,hs],e,?_⟩
  rw [e,Complex.ofReal_ne_zero];exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht) co) (dnz hd ht)
lemma fp_cont (t:ℝ){d:ℝ}(hd:d≠0)(ht:t≠0):ContinuousAt (fp t) d:=by
  have a:ContinuousAt (fun x:ℝ=>x*t/2) d:=(continuousAt_id.mul_const t).div_const _
  have b:ContinuousAt (fun x:ℝ=>x/2) d:=continuousAt_id.div_const _
  have l:ContinuousAt ld d:=((M2OddGapFourier.tanh_cont.continuousAt.comp b).div_const _).add (continuous_cosh.continuousAt.div continuous_sinh.continuousAt (sinh_ne_zero.mpr hd))
  exact (((continuous_cos.continuousAt.comp a).const_mul _).sub ((continuous_sin.continuousAt.comp a).mul l)).div (dd t hd).continuousAt (dnz hd ht)
theorem residue {d t:ℝ}(hd:d≠0)(ht:t≠0)(hs:sin (d*t/2)=0):
    Tendsto (fun s:ℝ=>(s-d:ℝ)*raw s (t:ℂ) (M 2)/Z s t) (𝓝[≠] d) (𝓝 (-2:ℂ)):=by
  have fz:f t d=0:=by simp [f,hs]
  have fpz:fp t d≠0:=by
    unfold fp;rw [hs,zero_mul,sub_zero];apply div_ne_zero _ (dnz hd ht);apply mul_ne_zero (div_ne_zero ht (by norm_num));intro he
    have e:=sin_sq_add_cos_sq (d*t/2);simp [hs,he] at e
  have num:=((fp_cont t hd ht).tendsto.mono_left (nhdsWithin_le_nhds (s:={d}ᶜ))).const_mul (-2:ℝ)
  have lim:=num.div (df hd ht).tendsto_slope fpz
  have endv:(-2*fp t d)/(fp t d)= -2:=by field_simp
  rw [endv] at lim
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp lim).congr'
  filter_upwards [((eventually_ne_nhds hd).filter_mono (nhdsWithin_le_nhds (s:={d}ᶜ))),self_mem_nhdsWithin] with s sn ss
  rw [numerator sn ht,partition sn ht];change (((-2*fp t s)/slope (f t) d s:ℝ):ℂ)=_
  rw [slope_def_field,fz,sub_zero,div_div_eq_mul_div];push_cast;ring
#print axioms normalized_value
#print axioms at_zero
#print axioms residue

end
end AdS4CFT3.M2FlavorInterference
