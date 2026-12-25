import AdS4CFT3.StripThermalCalibration
/-! The finite calibration offset is uniformly bounded even as the
turning point approaches the planar horizon. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set
theorem black_bounds {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    1-t^3≤black (Z*t) ∧ black (Z*t)≤1:=by
  have h:0≤Z*t:=mul_nonneg hZ.1.le ht.1.le
  have H:Z*t≤t:=by nlinarith [mul_nonneg (sub_nonneg.mpr hZ.2.le) ht.1.le]
  unfold black
  constructor
  · exact sub_le_sub_left (pow_le_pow_left₀ h H 3) 1
  · exact sub_le_self _ (pow_nonneg h _)

theorem calibration_bounded {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    -1≤cal Z t ∧ cal Z t≤1:=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have bb:=black_bounds hZ ht
  set B:=sqrt (black (Z*t))
  set Q:=sqrt (1-t^4)
  have Bp:0<B:=sqrt_pos.mpr (black_pos hz)
  have Qp:0<Q:=sqrt_pos.mpr (StripRT.turnPositive ht)
  have Bs:B^2=black (Z*t):=sq_sqrt (black_pos hz).le
  have Qs:Q^2=1-t^4:=sq_sqrt (StripRT.turnPositive ht).le
  have t2:t^2≤1:=pow_le_one₀ ht.1.le ht.2.le
  have t3:t^3≤1:=pow_le_one₀ ht.1.le ht.2.le
  have t4:t^4≤t^2:=by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr t2)]
  have Bl:B≤1:=by nlinarith
  have Ql:1-t^4≤Q:=by nlinarith [mul_nonneg Qp.le (show 0≤1-Q by nlinarith)]
  have lower:1-t^2≤Q/B:=by
    apply (le_div_iff₀ Bp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr t2) (sub_nonneg.mpr Bl)]
  have upper:Q/B≤1+t^2:=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,Qs,Bs]
    apply (div_le_iff₀ (black_pos hz)).mpr
    have b1:=mul_le_mul_of_nonneg_right bb.1 (sq_nonneg (1+t^2))
    have h1:0≤t^2*(1-t)*(1+t^2):=mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.2.le)) (by positivity)
    have h2:0≤t^2*(1-t^3)*(1+t^2):=mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr t3)) (by positivity)
    nlinarith [h1,h2]
  change -1≤(Q/B-1)/t^2 ∧ (Q/B-1)/t^2≤1
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos ht.1)).mpr;linarith
  · apply (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr;linarith

#print axioms calibration_bounded
end AdS4CFT3.StripThermal
