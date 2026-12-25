import AdS4CFT3.DiskQESCovariantRadialJacobiUVKineticLimit

/-! # True quadratic UV suppression of normalized height coupling

The actual background temporal slope is O(t²).
The explicit divided height/radial mixed coefficients
therefore vanish at least quadratically at the UV rim.
This exact bound permits the true scaled normalizable
slope readout from the finite original boundary flux,
rather than mistaking a nonzero height mixing term
for additional UV boundary data.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_height_coupling_quadratic_bound {t h p a:ℝ} (T:t∈Ioo (0:ℝ) 1)
    (H:|h|≤1/16) (P:|p|≤t^2/8) (A:|a|≤t^2/4):
    |radialHeightCouplingOne t h p a (radialCovariantDet t h p a)|≤32*t^2 ∧
    |radialHeightCouplingThree t h a (radialCovariantDet t h p a)|≤32*t^2:=by
  let d:=radialCovariantDet t h p a
  obtain ⟨D0,D1,_,_,_,_⟩:=radial_small_jet_determinant_bounds T H P A
  have d0:(7/8:ℝ)≤d:=D0
  have d1:d≤2:=D1.trans (by norm_num)
  have dpos:0<d:=lt_of_lt_of_le (by norm_num) d0
  have DN:(1/8:ℝ)≤(sqrt d)^3:=by
    have L:(1/2:ℝ)≤sqrt d:=by
      rw [←sqrt_sq (by norm_num : (0:ℝ)≤1/2)]
      exact sqrt_le_sqrt (by linarith only [d0])
    have M:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) L 3
    norm_num at M
    exact M
  have DP:0<(sqrt d)^3:=pow_pos (sqrt_pos.mpr dpos) _
  obtain ⟨α0,α1⟩:=radial_small_redshift_bound H
  have α2:(redshift h)^2≤4:=by
    have M:=pow_le_pow_left₀ α0.le α1 2
    norm_num at M
    exact M
  have V0:0<ang t:=ang_pos T
  have V1:ang t≤1:=by unfold ang;linarith only [sq_nonneg t]
  have t2:t^2≤1:=by simpa using pow_le_pow_left₀ T.1.le T.2.le 2
  have a1:|a|≤1:=by linarith only [A,t2]
  have p1:|p|≤1:=by linarith only [P,t2]
  have a2:a^2≤t^2/4:=by
    rw [←sq_abs]
    calc
      _≤|a|:=by nlinarith only [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr a1)]
      _≤_:=A
  have a3:|a|^3≤t^2/4:=by
    calc
      _≤|a|:=by
        have X:(|a|)^2≤1:=pow_le_one₀ (abs_nonneg _) a1
        nlinarith only [mul_le_mul_of_nonneg_right X (abs_nonneg a)]
      _≤_:=A
  have N1:redshift h*ang t*a^2*|p|≤2*1*(t^2/4)*1:=by
    gcongr
  have N2:2*d*redshift h*|a|+(redshift h)^2*ang t*|a|^3≤2*2*2*(t^2/4)+4*1*(t^2/4):=by
    gcongr
  constructor
  · change |-(redshift h*ang t*a^2*p)/(sqrt d)^3|≤32*t^2
    rw [abs_div,abs_neg,abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg α0.le V0.le) (sq_nonneg a)),abs_of_pos DP]
    calc
      _≤(2*1*(t^2/4)*1)/(sqrt d)^3:=div_le_div_of_nonneg_right N1 DP.le
      _≤(2*1*(t^2/4)*1)/(1/8:ℝ):=div_le_div_of_nonneg_left (by positivity) (by norm_num) DN
      _≤_:=by nlinarith only [sq_nonneg t]
  · change |(2*d*redshift h*a+(redshift h)^2*ang t*a^3)/(sqrt d)^3|≤32*t^2
    rw [abs_div,abs_of_pos DP]
    have E:|2*d*redshift h*a+(redshift h)^2*ang t*a^3|≤2*d*redshift h*|a|+(redshift h)^2*ang t*|a|^3:=by
      apply (abs_add_le _ _).trans_eq
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_pos dpos,
        abs_of_pos α0,abs_of_pos V0,abs_pow]
    calc
      _≤(2*2*2*(t^2/4)+4*1*(t^2/4))/(sqrt d)^3:=div_le_div_of_nonneg_right (E.trans N2) DP.le
      _≤(2*2*2*(t^2/4)+4*1*(t^2/4))/(1/8:ℝ):=div_le_div_of_nonneg_left (by positivity) (by norm_num) DN
      _≤_:=by nlinarith only [sq_nonneg t]

theorem SmallActualCovariantRadialSolution.actual_uv_height_coupling_order {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    |S.modeJacobiCoefficient 0 1 t/sqrt (radialWeight t)|≤32*t^2 ∧
    |S.modeJacobiCoefficient 0 3 t/sqrt (radialWeight t)|≤32*t^2 := by
  have T0:=Ioo_subset_Icc_self T
  have H:|S.height t|≤1/16:=by
    unfold SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ T0]
    exact (radial_small_box_bounds S.pair ⟨t,T0⟩).1
  obtain ⟨P,A⟩:=S.actual_slope_bounds ⟨t,T0⟩
  have P0:|radialClosedHeightExtension S.spaceSlope t|≤t^2/8:=by
    rw [radial_closed_height_extension_eq _ T0];exact P
  have A0:|radialClosedHeightExtension S.timeSlope t|≤t^2/4:=by
    rw [radial_closed_height_extension_eq _ T0];exact A
  obtain ⟨D,_,_,_,_,_⟩:=radial_small_jet_determinant_bounds T H P0 A0
  have DP:0<radialCovariantDet t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
      (radialClosedHeightExtension S.timeSlope t):=lt_of_lt_of_le (by norm_num) D
  rw [S.mode_jacobi_coefficient_exact 0 1 T,S.mode_jacobi_coefficient_exact 0 3 T,
    radial_height_coupling_one_exact T _ _ _ DP,radial_height_coupling_three_exact T _ _ _ DP]
  exact radial_height_coupling_quadratic_bound T H P0 A0

#print axioms SmallActualCovariantRadialSolution.actual_uv_height_coupling_order
end AdS4CFT3.DiskQES.Covariant
