import AdS4CFT3.MassGasTwoExact
import AdS4CFT3.MassGasSinhc
import AdS4CFT3.MassGasVariance

/-! # Finite-rank mass susceptibilities of U(2) × U(2) ABJM
k=1 and k=2. The partition, its curvature, and the actual probability
variance are unconditional matrix integral theorems. Only c_T uses the
explicit integrated supersymmetric Ward bridge (one free real scalar = 1).
The k=1 answer is the full theory including its free sector. -/
noncomputable section
namespace AdS4CFT3.MassGas.Two
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

lemma re1 (m:ℝ) : (partition 1 2 m).re=(16*π*sinhc (π*m)*cosh (π/2*m))⁻¹ := by
  rcases eq_or_ne m 0 with rfl|hm
  · rw [partition_k1_zero,Complex.ofReal_re];simp [sinhc_zero,one_div]
  · rw [partition_k1_nonzero hm,Complex.ofReal_re,sinhc_off (mul_ne_zero pi_pos.ne' hm),
      show π/2*m=π*m/2 by ring]
    field_simp [hm,pi_pos.ne',sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' hm)] <;> ring
lemma re2 (m:ℝ) : (partition 2 2 m).re=(32*π^2*sinhc (π*m)^2)⁻¹ := by
  rcases eq_or_ne m 0 with rfl|hm
  · rw [partition_k2_zero,Complex.ofReal_re];simp [sinhc_zero,one_div]
  · rw [partition_k2_nonzero hm,Complex.ofReal_re,sinhc_off (mul_ne_zero pi_pos.ne' hm)]
    field_simp [hm,pi_pos.ne',sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' hm)] <;> ring

lemma free1 : free 1 2=(fun m:ℝ=>log (16*π)+(LS π m+LC (π/2) m)) := by
  funext m;rw [free,re1,log_inv,neg_neg,
    log_mul (mul_ne_zero (by positivity) (sinhc_pos _).ne') (cosh_pos _).ne',
    log_mul (by positivity) (sinhc_pos _).ne'];unfold LS LC;ring
lemma free2 : free 2 2=(fun m:ℝ=>log (32*π^2)+(LS π m+LS π m)) := by
  funext m;rw [free,re2,log_inv,neg_neg,log_mul (by positivity) (pow_ne_zero _ (sinhc_pos _).ne'),
    log_pow];unfold LS;ring

theorem hessian_k1 : deriv (deriv (free 1 2)) 0 = 7*π^2/12 := by
  have i2 (f:ℝ→ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by rw [show 2=1+(1:ℕ) by decide,iteratedDeriv_succ,iteratedDeriv_one]
  rw [←i2,free1,iteratedDeriv_const_add (n:=2) (by decide),
    iteratedDeriv_fun_add (smooth_LS π).contDiffAt (smooth_LC (π/2)).contDiffAt,LS_hessian,LC_hessian];ring
theorem hessian_k2 : deriv (deriv (free 2 2)) 0 = 2*π^2/3 := by
  have i2 (f:ℝ→ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by rw [show 2=1+(1:ℕ) by decide,iteratedDeriv_succ,iteratedDeriv_one]
  rw [←i2,free2,iteratedDeriv_const_add (n:=2) (by decide),
    iteratedDeriv_fun_add (smooth_LS π).contDiffAt (smooth_LS π).contDiffAt,LS_hessian];ring

theorem variance_k1 : variance (@total 2) (ensemble 1 2)=7*π^2/3 := by
  have h := susceptibility (k:=1) (by decide) 2;rw [hessian_k1] at h;linarith
theorem variance_k2 : variance (@total 2) (ensemble 2 2)=8*π^2/3 := by
  have h := susceptibility (k:=2) (by decide) 2;rw [hessian_k2] at h;linarith

theorem charge_k1 {c:ℝ} (h:MassWard 1 2 c) : c=112/3 := by
  rw [MassWard,hessian_k1] at h;rw [h];field_simp <;> norm_num
theorem charge_k2 {c:ℝ} (h:MassWard 2 2 c) : c=128/3 := by
  rw [MassWard,hessian_k2] at h;rw [h];field_simp <;> norm_num

end AdS4CFT3.MassGas.Two
