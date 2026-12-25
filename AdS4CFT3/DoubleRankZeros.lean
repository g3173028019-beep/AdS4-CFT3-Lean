import AdS4CFT3.DoubleRankExact
/-! # Simple real zeros and sign reversal versus the nonvanishing bulk saddle
These are finite-N results, and do not locate a thermodynamic phase
transition. They rule out the naive *everywhere positive* two-real gas. -/
noncomputable section
namespace AdS4CFT3.MassGas.Double
open AdS4CFT3.MassGas Real Filter Set
open scoped Topology
def D (m t:ℝ):=8*cosh (π*m/2)*cosh (π*t/2)*sinh (π*m)*sinh (π*t)
lemma Dnz {m t:ℝ} (hm:m≠0) (ht:t≠0):D m t≠0:=by
  unfold D;exact mul_ne_zero (mul_ne_zero (by positivity) (sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' hm))) (sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' ht))
theorem simple_zero {m t:ℝ} (hm:m≠0) (ht:t≠0) (hz:Mixed.sourceZ 1 2 m (t:ℂ)=0):
    let slope:=(π*m/2)*cos (π*m*t/2)/D m t
    slope≠0 ∧ HasDerivAt (fun s:ℝ=>(Mixed.sourceZ 1 2 m s).re) slope t:=by
  have hd:=Dnz hm ht
  have hn:sin (π*m*t/2)=0:=by
    rw [full_partition hm ht,Complex.ofReal_eq_zero] at hz
    rcases div_eq_zero_iff.mp hz with h|h
    · exact h
    · exact (hd h).elim
  have hc:cos (π*m*t/2)≠0:=by
    intro h;have H:=sin_sq_add_cos_sq (π*m*t/2);rw [hn,h] at H;norm_num at H
  refine ⟨div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero pi_pos.ne' hm) (by norm_num)) hc) hd,?_⟩
  have hD:DifferentiableAt ℝ (D m) t:=by unfold D;fun_prop
  have hN:=(((hasDerivAt_id' t).const_mul (π*m)).div_const 2).sin
  have h:HasDerivAt (fun s:ℝ=>sin (π*m*s/2)/D m s) ((π*m/2)*cos (π*m*t/2)/D m t) t:=by
    apply (hN.div hD.hasDerivAt hd).congr_deriv
    try dsimp
    rw [hn];field_simp [hd] <;> ring
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ht] with s hs
  rw [full_partition hm hs,Complex.ofReal_re];rfl
theorem explicit_negative : (Mixed.sourceZ 1 2 1 (3:ℂ)).re<0:=by
  have h:=full_partition (m:=1) (t:=3) (by norm_num) (by norm_num)
  have h1:π*1*3/2=π/2+π:=by ring
  rw [h1,sin_add_pi,sin_pi_div_two] at h
  change (Mixed.sourceZ 1 2 1 ((3:ℝ):ℂ)).re<0
  rw [h,Complex.ofReal_re];apply div_neg_of_neg_of_pos (by norm_num)
  exact mul_pos (mul_pos (by positivity) (sinh_pos_iff.mpr (by positivity))) (sinh_pos_iff.mpr (by positivity))
theorem no_uniform_positive_strip {r:ℝ} (hr:0<r):
    ∃m t:ℝ,0<m ∧ 0<t ∧ t<r ∧ Mixed.sourceZ 1 2 m (t:ℂ)=0 ∧
      AdS4CFT3.STU.Two.Meets m t (sqrt (1+m^2)) (sqrt (1+t^2)):=by
  let t:=r/2
  let m:=2/t
  have ht:0<t:=by unfold t;positivity
  have hm:0<m:=by unfold m;positivity
  refine ⟨m,t,hm,ht,by unfold t;linarith,?_,AdS4CFT3.STU.Two.two_real m t⟩
  apply (zero_locus hm.ne' ht.ne').mpr
  refine ⟨1,?_⟩;simp [m,div_mul_cancel₀ _ ht.ne']
end AdS4CFT3.MassGas.Double
