import AdS4CFT3.RealMassSupport
import AdS4CFT3.RealMassSecant
/-! # Nonlinear physical fixed-real-mass condensate, differentiated at finite rank
The exact sphere integral has a smooth physical one-point function. Its leading term
is obtained by a two-sided nonlinear supporting slope, not formal differentiation
of a thermodynamic asymptotic. -/
noncomputable section
namespace AdS4CFT3.MassGas.Condensate
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

def F (k:ℕ) (m:ℝ) := Tilt.rate k*sqrt (1+m^2)
def G (k:ℕ) (m:ℝ) := Tilt.rate k*m/sqrt (1+m^2)
lemma free_limit {k:ℕ} (hk:0<k) (m:ℝ) :
    Tendsto (fun n:ℕ=>MassGas.free k n m/Tilt.size n) atTop (𝓝 (F k m)) := by
  have H:=RealMass.physical_large_N hk m
  rw [sqrt_mul (by positivity : 0≤2*(k:ℝ))] at H
  simpa only [F,Tilt.rate,Tilt.size,mul_assoc] using H
lemma F_has (k:ℕ) (m:ℝ) : HasDerivAt (F k) (G k m) m := by
  have hp:0<1+m^2:=by positivity
  have H:=((((hasDerivAt_id' m).fun_pow 2).const_add 1).sqrt hp.ne').const_mul (Tilt.rate k)
  apply H.congr_deriv;unfold G;dsimp;ring
lemma coord_mono : StrictMonoOn coord (Ioi 0) := by
  intro x hx y hy hxy;unfold coord
  have H:=sinh_strictMono (mul_lt_mul_of_pos_left hxy (show (0:ℝ)<π/2 by positivity))
  have hp:0<sinh (π/2*x) := sinh_pos_iff.mpr (mul_pos (by positivity) hx)
  exact pow_lt_pow_left₀ H hp.le (by decide)
lemma coord'_pos {m:ℝ} (hm:0<m) : 0<coord' m := by
  have h:=sinh_pos_iff.mpr (mul_pos (show 0<π/2 by positivity) hm);unfold coord';positivity

lemma charge_limit_pos {k:ℕ} (hk:0<k) {m:ℝ} (hm:0<m) :
    Tendsto (fun n:ℕ=>chargeQ k n (coord m)/Tilt.size n) atTop (𝓝 (G k m/coord' m)) := by
  apply support_gradient_limit (S:=Ioi (0:ℝ)) isOpen_Ioi hm (coord'_pos hm) (coord_has m) coord_mono (F_has k m)
    (f:=fun n y=>MassGas.free k n y/Tilt.size n) (fun y _=>free_limit hk y)
  intro n y hy
  rw [←sub_div]
  apply (div_le_div_of_nonneg_right (physical_support hk n m y) (Tilt.size_nonneg n)).trans_eq
  ring
lemma derivative_limit_pos {k:ℕ} (hk:0<k) {m:ℝ} (hm:0<m) :
    Tendsto (fun n:ℕ=>deriv (MassGas.free k n) m/Tilt.size n) atTop (𝓝 (G k m)) := by
  have H:=(charge_limit_pos hk hm).mul_const (coord' m)
  rw [div_mul_cancel₀ _ (coord'_pos hm).ne'] at H
  apply H.congr;intro n;rw [finite_derivative hk];ring

lemma coord_neg (m:ℝ) : coord (-m)=coord m := by simp [coord]
lemma coord'_neg (m:ℝ) : coord' (-m)= -coord' m := by simp [coord']
lemma G_neg (k:ℕ) (m:ℝ) : G k (-m)= -G k m := by simp [G,neg_div]
/-- The normalized integrated one-point insertion at any real physical mass. -/
theorem physical_derivative_limit {k:ℕ} (hk:0<k) (m:ℝ) :
    Tendsto (fun n:ℕ=>deriv (MassGas.free k n) m/Tilt.size n) atTop
      (𝓝 ((π/3*sqrt (2*(k:ℝ)))*m/sqrt (1+m^2))) := by
  change Tendsto _ atTop (𝓝 (G k m))
  rcases lt_trichotomy m 0 with hm | he | hm
  · have H:=(derivative_limit_pos hk (neg_pos.mpr hm)).neg
    rw [G_neg,neg_neg] at H
    apply H.congr;intro n
    simp only [finite_derivative hk,coord_neg,coord'_neg,mul_neg,neg_div,neg_neg]
  · subst m;simp only [finite_derivative hk,coord',mul_zero,sinh_zero,mul_zero,zero_mul,zero_div,G]
    exact tendsto_const_nhds
  · exact derivative_limit_pos hk hm
end AdS4CFT3.MassGas.Condensate
