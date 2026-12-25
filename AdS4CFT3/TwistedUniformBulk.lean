import AdS4CFT3.TwistedBulkTrack
/-! # Uniformity in the bulk for both actual Cartan equations of the pole-free trial
The quantile is not fixed here: on every compact [a,b]⊂(0,1), the worst
unscaled rational Bethe-product error tends to zero.
No endpoint control nor nearby exact roots are asserted. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Set Filter
open scoped Topology
private theorem local_cancel (side:Bool)(q:ℝ):
    cartanPhase side q+gaugeSign side*(0-0-2*(Real.pi/2)*(-symSpacing*symX q/2)/symSpacing^2)=0:=by
  cases side <;>simp [cartanPhase,gaugeSign,symU,symV,symX,symSpacing] <;>
    field_simp [Real.pi_ne_zero,show Real.sqrt 2≠0 from (Real.sqrt_pos.2 (by norm_num)).ne'] <;>ring
theorem shifted_along {r i:ℕ→ℕ}{t:ℝ}(T:BulkTrack r i t)(side:Bool):
    Tendsto (fun N=>shiftedLogged side (r N) (i N)) atTop (𝓝 0):=by
  let q:=fun N=>origin (r N) (i N)
  let D:=symSpacing;let K:=Real.pi/2
  have hD:0<D:=by dsimp [D,symSpacing];positivity
  have hq:=T.phase
  have hs:Tendsto (fun n=>scaleN (r n)) atTop (𝓝 0):=((tendsto_nhdsWithin_iff.1 scaleN_limit).1).comp T.grows
  have hx:Tendsto (fun N=>symX (q N)) atTop (𝓝 (symX t)):=(show Continuous symX by unfold symX;fun_prop).continuousAt.tendsto.comp hq
  have hcp:Continuous (cartanPhase side):=by cases side <;>unfold cartanPhase symU symV <;>simp <;>fun_prop
  have hv:Tendsto (fun N=>cartanPhase side (q N)) atTop (𝓝 (cartanPhase side t)):=hcp.continuousAt.tendsto.comp hq
  have hd:Tendsto (fun N=>denom D (K*scaleN (r N))) atTop (𝓝 (D^2)):=by
    simpa only [denom,mul_zero,zero_pow (by decide:2≠0),add_zero] using (tendsto_const_nhds (x:=D^2)).add ((hs.const_mul K).pow 2)
  have hz:Tendsto (fun N=>(residue (center (r N) (i N))).re) atTop (𝓝 (-D*symX t/2)):=by
    exact ((hx.const_mul (-D)).div_const 2).congr' (T.valid.mono fun N HI=>(residue_profile HI.2).symm)
  have hre':=hv.add ((((track_arm T false true).sub (track_arm T false false)).sub
    ((hz.const_mul (2*K)).div hd (pow_ne_zero _ hD.ne'))).const_mul (gaugeSign side))
  rw [local_cancel side t] at hre'
  have hre:Tendsto (fun N=>(shiftedLogged side (r N) (i N)).re) atTop (𝓝 0):=
    hre'.congr' (T.valid.mono fun N HI=>(residual_formula side HI.2 HI.1).1.symm)
  have him':=((track_arm T true true).add (track_arm T true false)).add
    (((hx.mul_const (K^2)).mul hs).div hd (pow_ne_zero _ hD.ne'))
  simp only [zero_add,mul_zero,zero_div] at him'
  have him:Tendsto (fun N=>(shiftedLogged side (r N) (i N)).im) atTop (𝓝 0):=
    him'.congr' (T.valid.mono fun N HI=>(residual_formula side HI.2 HI.1).2.symm)
  have z:=((Complex.continuous_ofReal.tendsto 0).comp hre).add (((Complex.continuous_ofReal.tendsto 0).comp him).mul_const Complex.I)
  simp only [Complex.ofReal_zero,zero_mul,add_zero,Function.comp_def] at z
  exact z.congr (fun N=>Complex.re_add_im (shiftedLogged side (r N) (i N)))
theorem product_along {r i:ℕ→ℕ}{t:ℝ}(T:BulkTrack r i t)(s:Bool):
    Tendsto (fun n=>betheProduct s (r n) (i n)) atTop (𝓝 1):=by
  have hE:=(Complex.continuous_exp.tendsto 0).comp (show Tendsto (fun n=>I*shiftedLogged s (r n) (i n)) atTop (𝓝 0) by simpa using (shifted_along T s).const_mul I)
  simp only [Complex.exp_zero,Function.comp_def] at hE
  exact hE.congr' (T.valid.mono fun n H=>(product_of_log s H.2 H.1).symm)
def openQuantile (N i:ℕ):ℝ:=origin (N+1) (i+1)
theorem regular_along {r i:ℕ→ℕ}{t:ℝ}(hr:Tendsto r atTop atTop)(ht:t∈Ioo 0 1)
    (hq:Tendsto (fun n=>openQuantile (r n) (i n)) atTop (𝓝 t))(s:Bool):
    Tendsto (fun n=>openProduct s (r n) (i n)) atTop (𝓝 1):=by
  have T:BulkTrack (fun n=>r n+1) (fun n=>i n+1) t:=⟨(tendsto_add_atTop_nat 1).comp hr,ht,hq⟩
  have hD:0<symSpacing:=by unfold symSpacing;positivity
  have hu:=(T.phase.const_mul symSpacing).pos_mul_atTop (mul_pos hD ht.1)
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp T.grows))
  have rad:Tendsto (fun n=>signedRadius (r n+1) (i n+1) 0) atTop atTop:=hu.congr (fun n=>by
    unfold signedRadius symSpacing symX;simp only [Function.comp_def,origin,Nat.cast_zero,zero_div];ring)
  have hd:=discarded_along rad s
  have he:=(product_along T s).div hd one_ne_zero
  simp only [div_one] at he
  apply he.congr';filter_upwards [hd.eventually_ne one_ne_zero] with n hn
  change betheProduct s (r n+1) (i n+1)/FiniteBethe.hyper (trialRatio s (r n+1) (i n+1) 0)=_
  rw [remove_endpoint,mul_div_cancel_right₀ _ hn]
theorem compact_uniform {a b ε:ℝ}(ha:0<a)(hb:b<1)(hε:0<ε)(s:Bool):
    ∀ᶠ N in atTop,∀i<N,openQuantile N i∈Icc a b→‖openProduct s N i-1‖<ε:=by
  by_contra! bad
  have hbad:∃ᶠ N in atTop,∃i<N,openQuantile N i∈Icc a b ∧ ε≤‖openProduct s N i-1‖:=by simpa using bad
  obtain ⟨r,hr,H⟩:=extraction_of_frequently_atTop hbad
  choose i hi hv hbad' using H
  obtain ⟨t,ht,φ,hφ,hlim⟩:=isCompact_Icc.tendsto_subseq hv
  have ht':t∈Ioo 0 1:=⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have e:=regular_along (r:=r∘φ) (i:=i∘φ) (hr.tendsto_atTop.comp hφ.tendsto_atTop) ht' hlim s
  have v:=((e.sub_const 1).norm).eventually (Iio_mem_nhds (by simpa using hε:‖(1:ℂ)-1‖<ε))
  obtain ⟨n,hn⟩:=v.exists
  exact not_lt_of_ge (hbad' (φ n)) hn
#print axioms compact_uniform
end AdS4CFT3.Twisted.RadialBethe
