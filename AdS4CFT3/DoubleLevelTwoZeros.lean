import AdS4CFT3.DoubleLevelTwoExact
/-! The true rank-two level-two partition has double, not crossing,
real zeros away from the coordinate axes. -/
noncomputable section
namespace AdS4CFT3.MassGas.Double
open AdS4CFT3.MassGas Real Set Filter
open scoped Topology
theorem quadratic_zero {m t:ℝ} (hm:m≠0) (ht:t≠0) (hz:Mixed.sourceZ 2 2 m (t:ℂ)=0):
    let c:=(π*m/2)^2/(8*sinh (π*m)^2*sinh (π*t)^2)
    0<c ∧ Tendsto (fun s:ℝ=>(Mixed.sourceZ 2 2 m s).re/(s-t)^2) (𝓝[≠] t) (𝓝 c):=by
  let D(s:ℝ):=8*sinh (π*m)^2*sinh (π*s)^2
  have h1:=sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' hm)
  have h2:=sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' ht)
  have hd:0<D t:=by unfold D;positivity
  have hn:sin (π*m*t/2)=0:=by
    rw [level_two hm ht,Complex.ofReal_eq_zero] at hz
    rcases div_eq_zero_iff.mp hz with h|h
    · exact (sq_eq_zero_iff).mp h
    · exact (hd.ne' h).elim
  have hc:cos (π*m*t/2)^2=1:=by simpa only [hn,zero_pow (by decide:2≠0),zero_add] using sin_sq_add_cos_sq (π*m*t/2)
  have hN:HasDerivAt (fun s:ℝ=>sin (π*m*s/2)) ((π*m/2)*cos (π*m*t/2)) t:=by
    apply ((((hasDerivAt_id' t).const_mul (π*m)).div_const 2).sin).congr_deriv
    try dsimp
    ring
  have hs:=hN.tendsto_slope
  have he:slope (fun s:ℝ=>sin (π*m*s/2)) t=(fun s=>(sin (π*m*s/2))/(s-t)):=by
    funext s;rw [slope_def_field,hn,sub_zero]
  rw [he] at hs
  have hC:Continuous D:=by unfold D;fun_prop
  have H:=(hs.pow 2).div ((hC.tendsto t).mono_left nhdsWithin_le_nhds) hd.ne'
  rw [mul_pow,hc,mul_one] at H
  refine ⟨div_pos (sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero pi_pos.ne' hm) (by norm_num))) hd,?_⟩
  apply H.congr'
  filter_upwards [(eventually_ne_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs0
  rw [level_two hm hs0,Complex.ofReal_re];dsimp only [D]
  change (sin (π*m*s/2)/(s-t))^2/D s=_
  rw [div_pow];unfold D;ring
end AdS4CFT3.MassGas.Double
