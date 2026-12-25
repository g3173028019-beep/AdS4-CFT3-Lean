import AdS4CFT3.DiskBlackBranePieces

/-!
# Admissible ultraviolet wall and the constant-height infrared cap

The wall is a short polynomial log-radius profile. For a positive safety
parameter c, the exterior clearance is at least 1/c; no near-horizon
Taylor expansion is used. The joined cap has zero inclination and hence
exact unrenormalized density 1/t³ independent of its redshift.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def wallU (c m t : ℝ) : ℝ := -c*m*t^5/5
def wallP (c m t : ℝ) : ℝ := -c*m*t^4
def capU (a V t : ℝ) : ℝ := V+log a-log t

theorem wall_d (c m t : ℝ) : HasDerivAt (wallU c m) (wallP c m t) t := by
  apply ((((hasDerivAt_id' t).fun_pow 5).const_mul (-c*m)).div_const 5).congr_deriv
  unfold wallP; ring

theorem wall_load_upper {c m t : ℝ} (hc : 0≤c) (hm : 0≤m) (ht : 0≤t) :
    load m t (wallU c m t)≤m*t^3 := by
  have U : wallU c m t≤0 := by
    unfold wallU
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hm) (pow_nonneg ht _)) (by norm_num)
  have E : exp (3*wallU c m t)≤1 := exp_le_one_iff.mpr (by linarith)
  unfold load; simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left E hm) (pow_nonneg ht 3)

theorem wall_sector {c scale t : ℝ} (hc : 1<c) (sp : 0<scale) (ht : t∈Ioo (0:ℝ) 1)
    (tc : t≤1/c) (X : scale^3*t^3≤1-1/c) :
    DiskSector (scale^3) t (wallU c (scale^3) t) (wallP c (scale^3) t) := by
  let m := scale^3
  let k := load m t (wallU c m t)
  have cp : 0<c := zero_lt_one.trans hc
  have mp : 0<m := pow_pos sp 3
  have x1 : m*t^3≤1 := X.trans (by linarith [one_div_pos.mpr cp])
  have kr : k≤m*t^3 := wall_load_upper cp.le mp.le ht.1.le
  have k0 : 0≤k := load_nonneg mp.le ht.1.le _
  have k1 : k<1 := (kr.trans X).trans_lt (by linarith [one_div_pos.mpr cp])
  have ct : c*t≤1 := by linarith [(le_div_iff₀ cp).mp tc,mul_comm c t]
  have posJ : 0<1+t*wallP c m t := by
    have Z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ct (sq_nonneg t)) (show 0≤m*t^2 by positivity)
    have W : c*(m*t^3)*t^2≤t := by
      calc
        _ = (m*t^3)*(c*t)*t := by ring
        _ ≤ 1*1*t := mul_le_mul_of_nonneg_right (mul_le_mul x1 ct (mul_nonneg cp.le ht.1.le) zero_le_one) ht.1.le
        _ = t := by ring
    unfold wallP
    linarith [show t*(-c*m*t^4) = -(c*(m*t^3)*t^2) by ring,ht.2]
  have tau := taper_pos ht k1
  have clear : 1/c≤taper t k := by
    unfold taper ang
    nlinarith [kr.trans X,mul_nonneg (sq_nonneg t) k0]
  have lower : 1≤c*taper t k := by linarith [(div_le_iff₀ cp).mp clear,mul_comm c (taper t k)]
  have ratio : loadRatio t k≤c*m*t^3 := by
    apply (div_le_iff₀ tau).mpr
    calc
      k ≤ m*t^3 := kr
      _ = (m*t^3)*1 := by ring
      _ ≤ (m*t^3)*(c*taper t k) := mul_le_mul_of_nonneg_left lower (mul_nonneg mp.le (pow_nonneg ht.1.le _))
      _ = _ := by ring
  refine ⟨k1,posJ,?_⟩
  calc
    wallP c m t = -t*(c*m*t^3) := by unfold wallP; ring
    _ ≤ _ := mul_le_mul_of_nonpos_left ratio (neg_nonpos.mpr ht.1.le)

theorem wall_density_bound {c scale t : ℝ} (hc : 1<c) (sp : 0<scale) (ht : t∈Ioo (0:ℝ) 1)
    (tc : t≤1/c) (st : scale*t≤1) (X : scale^3*t^3≤1-1/c) :
    excessDensity (scale^3) (wallU c (scale^3)) (wallP c (scale^3)) t ≤ c^2+c*scale^2 := by
  let m := scale^3
  let p := wallP c m t
  let k := load m t (wallU c m t)
  have mp : 0<m := pow_pos sp 3
  have cp : 0<c := zero_lt_one.trans hc
  have S := wall_sector hc sp ht tc X
  have k0 : 0≤k := load_nonneg mp.le ht.1.le _
  have kr : k≤m*t^3 := wall_load_upper cp.le mp.le ht.1.le
  have w0 : 0<1-k := sub_pos.mpr S.exterior
  have clear : 1/c≤1-k := by linarith [kr.trans X]
  have low : 1≤c*(1-k) := by linarith [(div_le_iff₀ cp).mp clear,mul_comm c (1-k)]
  have A : ang t≤1 := by unfold ang; linarith [sq_nonneg t]
  have j : 1+t*p ≤ 1 := by
    have w : p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le) mp.le)
      (pow_nonneg ht.1.le 4)
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.1.le w]
  have j2 : (1+t*p)^2≤1 := pow_le_one₀ S.incline.le j
  have B : ang t*k*(1+t*p)^2/(1-k) ≤ c*m*t^3 := by
    apply (div_le_iff₀ w0).mpr
    calc
      _ ≤ 1*k*1 := mul_le_mul (mul_le_mul_of_nonneg_right A k0) j2 (sq_nonneg _) (by simpa using k0)
      _ ≤ (m*t^3)*(c*(1-k)) := by
        simpa using (mul_le_mul kr low zero_le_one (mul_nonneg mp.le (pow_nonneg ht.1.le 3)))
      _ = _ := by ring
  have g := gram_ge_one ht S.exterior k0 p
  have R : sqrt (gram t k p) ≤ gram t k p := by
    apply sqrt_le_iff.mpr
    exact ⟨zero_le_one.trans g,by nlinarith [mul_nonneg (zero_le_one.trans g) (sub_nonneg.mpr g)]⟩
  rw [gram_vacuum_plus S.exterior p] at R
  have hR : sqrt (gram t k p)-1 ≤ p^2+c*m*t^3 := by
    rw [gram_vacuum_plus S.exterior p]
    linarith [mul_le_mul_of_nonneg_right A (sq_nonneg p)]
  change (sqrt (gram t k p)-1)/t^2 ≤ _
  apply (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr
  apply hR.trans
  have x0 : 0≤m*t^3 := mul_nonneg mp.le (pow_nonneg ht.1.le _)
  have x1 : m*t^3≤1 := X.trans (by linarith [one_div_pos.mpr cp])
  have k2 : (m*t^3)^2≤1 := pow_le_one₀ x0 x1
  have s2 := mul_le_mul_of_nonneg_left st (sq_nonneg scale)
  have h1 := mul_le_mul_of_nonneg_right k2 (mul_nonneg (sq_nonneg c) (sq_nonneg t))
  have h2 := mul_le_mul_of_nonneg_right s2 (mul_nonneg cp.le (sq_nonneg t))
  dsimp only [p,wallP,m] at *
  nlinarith

theorem cap_d (a V t : ℝ) (ht : 0<t) : HasDerivAt (capU a V) (-1/t) t := by
  apply ((Real.hasDerivAt_log ht.ne').const_sub (V+log a)).congr_deriv
  ring

theorem cap_load {a t : ℝ} (ha : 0<a) (ht : 0<t) (m V : ℝ) :
    load m t (capU a V t)=load m a V := by
  have E (x : ℝ) (hx : 0<x) : exp (3*log x)=x^3 := by
    rw [show 3*log x=log x+log x+log x by ring,exp_add,exp_add,exp_log hx]
    ring
  unfold load capU
  rw [show 3*(V+log a-log t)=3*V+3*log a-3*log t by ring,exp_sub,exp_add,E a ha,E t ht]
  field_simp [ht.ne'] <;> ring

theorem cap_lagrangian {t : ℝ} (ht : 0<t) (k : ℝ) : lagrangian t k (-1/t)=1/t^3 := by
  have J : 1+t*(-1/t)=0 := by field_simp [ht.ne'] <;> ring
  have A : ang t*(-1/t)-t = -1/t := by unfold ang; field_simp [ht.ne'] <;> ring
  unfold lagrangian gram
  rw [J,A]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div,zero_add,sqrt_sq_eq_abs]
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le)]
  field_simp [ht.ne'] <;> ring

theorem cap_tangent {m t u p v : ℝ} (h : DiskSector m t u p) (hm : 0<m) (ht : t∈Ioo (0:ℝ) 1)
    (e : load m t v<1) : firstVariation t (load m t u) p (v-u) (-1/t-p) ≤
      1/t^3-lagrangian t (load m t u) p := by
  rw [←cap_lagrangian ht.1 (load m t v)]
  apply tangent_on_closed_sector h hm ht e
  · have j : 1+t*(-1/t)=0 := by field_simp [ht.1.ne'] <;> ring
    rw [j]
  · have c := top_incline ht e
    have P := div_pos (sub_pos.mpr e) (taper_pos ht e)
    have r := (div_le_iff₀ ht.1).mpr (show -1 ≤ -t*loadRatio t (load m t v)*t by linarith [mul_comm t (-t*loadRatio t (load m t v))])
    exact r

#print axioms wall_density_bound
#print axioms cap_tangent
end AdS4CFT3.DiskThermal.BlackBrane
