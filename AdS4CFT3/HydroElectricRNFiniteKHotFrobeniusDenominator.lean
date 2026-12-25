import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCoefficients
/-!
# Nonextremal Frobenius denominator bound across the causal axis
For κ=3−a>0 and |s|≤κ/4, every n≥1 has
|n(κn+2s)|≥κ n²/2>0. This disk straddles Re s=0 and
explicitly stays away from all regular-singular resonances
s=−nκ/2. The estimate is uniform in n and is the
denominator basis for genuine convergent horizon expansion.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def frobDisk (a:ℝ):Set ℂ:={s|‖s‖≤hotKappa a/4}

lemma frob_kappa_pos {a:ℝ} (hot:a<3):0<hotKappa a:=sub_pos.mpr hot

theorem frobDen_norm_lower {a:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a)
    {n:ℕ} (N:0<n):
    hotKappa a*(n:ℝ)^2/2≤‖frobDen a s n‖:=by
  have kp:=frob_kappa_pos hot
  have nr:0<(n:ℝ):=by exact_mod_cast N
  have n1:1≤(n:ℝ):=by exact_mod_cast Nat.succ_le_of_lt N
  have T:‖(hotKappa a:ℂ)*(n:ℂ)‖≤
      ‖(hotKappa a:ℂ)*(n:ℂ)+2*s‖+‖2*s‖:=by
    have E:(hotKappa a:ℂ)*(n:ℂ)=((hotKappa a:ℂ)*(n:ℂ)+2*s)-(2*s):=by ring
    calc
      _=‖((hotKappa a:ℂ)*(n:ℂ)+2*s)-(2*s)‖:=congrArg norm E
      _≤‖(hotKappa a:ℂ)*(n:ℂ)+2*s‖+‖2*s‖:=norm_sub_le _ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos kp,Complex.norm_natCast,
    norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at T
  have Sn:‖s‖≤hotKappa a/4:=S
  have H:hotKappa a*(n:ℝ)/2≤‖(hotKappa a:ℂ)*(n:ℂ)+2*s‖:=by
    nlinarith [mul_nonneg kp.le (sub_nonneg.mpr n1)]
  have J:=mul_le_mul_of_nonneg_left H nr.le
  unfold frobDen
  rw [norm_mul,Complex.norm_natCast]
  nlinarith

lemma frobDen_ne_zero {a:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a) {n:ℕ} (N:0<n):
    frobDen a s n≠0:=by
  have kp:=frob_kappa_pos hot
  have nr:0<(n:ℝ):=by exact_mod_cast N
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (frobDen_norm_lower hot S N))

lemma frobDen_inverse_bound {a:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a) {n:ℕ} (N:0<n):
    ‖(frobDen a s n)⁻¹‖≤2/(hotKappa a*(n:ℝ)^2):=by
  have kp:=frob_kappa_pos hot
  have nr:0<(n:ℝ):=by exact_mod_cast N
  have lower:=frobDen_norm_lower hot S N
  rw [norm_inv,inv_eq_one_div]
  calc
    _≤1/(hotKappa a*(n:ℝ)^2/2):=one_div_le_one_div_of_le (by positivity) lower
    _=2/(hotKappa a*(n:ℝ)^2):=by ring

lemma frobDisk_mem_of_norm_lt {a:ℝ} {s:ℂ} (H:‖s‖<hotKappa a/4):s∈frobDisk a:=H.le

lemma frobDisk_contains_negative_axis {a:ℝ} (hot:a<3):
    (-(hotKappa a:ℂ)/8)∈frobDisk a∧ (-(hotKappa a:ℂ)/8).re<0:=by
  have C:=frob_kappa_pos hot
  constructor
  · change ‖-(hotKappa a:ℂ)/8‖≤hotKappa a/4
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos C,
      show ‖(8:ℂ)‖=8 by norm_num]
    linarith
  · rw [div_ofNat_re,neg_re,ofReal_re]
    linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
