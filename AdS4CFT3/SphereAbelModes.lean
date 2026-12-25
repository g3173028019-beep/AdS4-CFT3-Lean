import AdS4CFT3.SphereFullDrop

/-! Regulator comparison by a real Abel Fourier expansion, away from and
up to (in the final integral) the interior tangent singularity. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section

def dropWeight (t:ℝ):ℝ:=t*(1/4-t^2)
def freq (k:ℕ):ℝ:=2*π*((k:ℝ)+1)
def abelDen (a t:ℝ):ℝ:=1+2*a*cos t+a^2
def abelWave (a t:ℝ):ℝ:=a*sin t/abelDen a t
def waveTerm (a t:ℝ)(k:ℕ):ℝ:=(-a)^k*a*sin (((k:ℝ)+1)*t)
def abelIntegrand (a t:ℝ):ℝ:=π/3*dropWeight t*abelWave a (2*π*t)
def abelIntegral (a b:ℝ):ℝ:=∫t in 0..b,abelIntegrand a t
def integratedTerm (a b:ℝ)(k:ℕ):ℝ:=π/3*((-a)^k*a)*(∫t in 0..b,dropWeight t*sin (freq k*t))

private theorem weight_bound {t:ℝ}(h:t∈Icc 0 1):|dropWeight t|≤1:=by
  have T:t^2≤1:=by nlinarith[mul_nonneg (sub_nonneg.mpr h.2) (show 0≤1+t by linarith[h.1])]
  have H:|1/4-t^2|≤1:=abs_le.mpr ⟨by linarith,by linarith[sq_nonneg t]⟩
  unfold dropWeight;rw[abs_mul,abs_of_nonneg h.1];exact (mul_le_mul h.2 H (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem abelDen_pos {a:ℝ}(ha:0≤a)(hA:a<1)(t:ℝ):0<abelDen a t:=by
  unfold abelDen;nlinarith[sq_pos_of_pos (sub_pos.mpr hA),mul_nonneg ha (show 0≤1+cos t by linarith[neg_one_le_cos t])]

private def waveEdge (a t:ℝ)(k:ℕ):ℝ:=(-a)^k*a*(sin (((k:ℝ)+1)*t)+a*sin ((k:ℝ)*t))/abelDen a t
private theorem wave_telescope {a:ℝ}(ha:0≤a)(hA:a<1)(t:ℝ)(k:ℕ):
    waveEdge a t k-waveEdge a t (k+1)=waveTerm a t k:=by
  have T:sin (((k:ℝ)+2)*t)+sin ((k:ℝ)*t)=2*cos t*sin (((k:ℝ)+1)*t):=by
    rw[show ((k:ℝ)+2)*t=((k:ℝ)+1)*t+t by ring,show (k:ℝ)*t=((k:ℝ)+1)*t-t by ring,sin_add,sin_sub];ring
  unfold waveEdge waveTerm;push_cast;rw[pow_succ,show (k:ℝ)+1+1=(k:ℝ)+2 by ring]
  field_simp[(abelDen_pos ha hA t).ne'];unfold abelDen;simp only[mul_comm t ((k:ℝ)+2)]
  linear_combination ((-a)^k*a^2)*T
private theorem wave_edge_limit {a:ℝ}(ha:0≤a)(hA:a<1)(t:ℝ):
    Tendsto (waveEdge a t) atTop (𝓝 0):=by
  let D:=abelDen a t
  have HP:Tendsto (fun k:ℕ=>a^k) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one ha hA
  have B:∀k:ℕ,|waveEdge a t k|≤a^k*(a*(1+a)/D):=by
    intro k;unfold waveEdge;rw[abs_div,abs_of_pos (abelDen_pos ha hA t),abs_mul,abs_mul,abs_pow,abs_neg,abs_of_nonneg ha]
    have S:|sin (((k:ℝ)+1)*t)+a*sin ((k:ℝ)*t)|≤1+a:=by
      apply (abs_add_le ..).trans;rw[abs_mul,abs_of_nonneg ha];exact add_le_add (abs_sin_le_one _) (mul_le_of_le_one_right ha (abs_sin_le_one _))
    calc
      _ ≤ a^k*a*(1+a)/abelDen a t:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left S (by positivity)) (abelDen_pos ha hA t).le
      _ = _ :=by unfold D;ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _=>norm_nonneg _) B (by simpa using HP.mul_const (a*(1+a)/D))

theorem wave_partial_limit {a:ℝ}(ha:0≤a)(hA:a<1)(t:ℝ):
    Tendsto (fun m=>∑k∈Finset.range m,waveTerm a t k) atTop (𝓝 (abelWave a t)):=by
  have H (m:ℕ):(∑k∈Finset.range m,waveTerm a t k)=abelWave a t-waveEdge a t m:=by
    induction m with
    | zero=>simp[waveEdge,abelWave]
    | succ k ih=>rw[Finset.sum_range_succ,ih,←wave_telescope ha hA];ring
  simpa only[H,sub_zero] using (tendsto_const_nhds (x:=abelWave a t)).sub (wave_edge_limit ha hA t)

def sinePrimitive (q t:ℝ):ℝ:= -dropWeight t*cos (q*t)/q+(1/4-3*t^2)*sin (q*t)/q^2-6*t*cos (q*t)/q^3+6*sin (q*t)/q^4

private theorem sinePrimitive_deriv {q:ℝ}(hq:q≠0)(x:ℝ):HasDerivAt (sinePrimitive q) (dropWeight x*sin (q*x)) x:=by
  have I:=hasDerivAt_id x
  have tD:HasDerivAt (fun t:ℝ=>q*t) q x:=by simpa using I.const_mul q
  have C:=((hasDerivAt_cos (q*x)).comp x tD);have S:=((hasDerivAt_sin (q*x)).comp x tD)
  have pD:HasDerivAt dropWeight (1/4-3*x^2) x:=by
    apply (I.mul ((hasDerivAt_const x (1/4:ℝ)).sub (hasDerivAt_pow 2 x))).congr_deriv;norm_num;ring
  have p2D:HasDerivAt (fun t:ℝ=>1/4-3*t^2) (-6*x) x:=by
    apply ((hasDerivAt_const x (1/4:ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (3:ℝ))).congr_deriv;norm_num;ring
  have J:=(((((pD.neg.mul C).div_const q).add ((p2D.mul S).div_const (q^2))).sub (((I.const_mul (6:ℝ)).mul C).div_const (q^3))).add ((S.const_mul (6:ℝ)).div_const (q^4)))
  apply J.congr_deriv;simp only[Function.comp_apply,Pi.neg_apply,id_eq];field_simp[hq];ring

theorem weight_sine_integral {q:ℝ}(hq:q≠0)(b:ℝ):
    (∫x in 0..b,dropWeight x*sin (q*x))=sinePrimitive q b:=by
  have C:Continuous (fun x:ℝ=>dropWeight x*sin (q*x)):=by unfold dropWeight;fun_prop
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x (_:x∈uIcc 0 b)=>sinePrimitive_deriv hq x) (C.intervalIntegrable 0 b)
  simpa only[sinePrimitive,dropWeight,mul_zero,sin_zero,cos_zero,zero_mul,neg_zero,zero_div,sub_zero,mul_one,zero_pow (by decide : 2≠0),add_zero] using H

theorem integrated_term_half (a:ℝ)(k:ℕ):integratedTerm a (1/2) k=(1/(8*π^2))*(a^(k+1)/((k:ℝ)+1)^3):=by
  have q:0<freq k:=by unfold freq;positivity
  have N:0<(k:ℝ)+1:=by positivity
  have T:freq k*(1/2)=((k:ℝ)+1)*π:=by unfold freq;ring
  have c:cos (((k:ℝ)+1)*π)=(-1:ℝ)^(k+1):=by simpa only[Nat.cast_add,Nat.cast_one] using cos_nat_mul_pi (k+1)
  have s:sin (((k:ℝ)+1)*π)=0:=by simpa only[Nat.cast_add,Nat.cast_one] using sin_nat_mul_pi (k+1)
  rw[integratedTerm,weight_sine_integral q.ne',sinePrimitive,T,c,s];norm_num only[dropWeight,one_div,mul_zero,zero_div,add_zero,sub_zero]
  have K:(-a)^k*(-1:ℝ)^k=a^k:=by rw[←mul_pow];simp
  rw[pow_succ,pow_succ];unfold freq
  field_simp[pi_ne_zero,N.ne'];linear_combination 24*a*K

#print axioms wave_partial_limit
#print axioms integrated_term_half
end
end AdS4CFT3.Scalar.SphereFlow
