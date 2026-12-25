import AdS4CFT3.TwistedFlavorHandleRoundComparison
/-!
# Unconditional lower comparison with the true round-sphere free energy

This ratio statement about *two original microscopic quantities* is
stronger than a comparison of their rank exponents. The exact ratio
requires the short-row coefficient; its strictly positive surplus
over the CS transport work does not.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Filter FlavorCertificate Independent Baryonic Chamber Chamber.Homotopy
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem genuine_lower_over_round {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (w:∀n,Point n)
    (S:∀n,State p (levelTime k hk) η (w n)) {c:ℝ} (hc:c<workRate p η k/sphereRate k) :
    ∀ᶠ n:ℕ in atTop,c<Real.log ‖physicalHandle k p η (w n)‖/(-Real.log (QuantumGas.reducedPartition k n)) := by
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have sp:=physical_sphere_rate_pos kp
  let W:=workRate p η k;let Q:ℕ→ℝ:=fun n=> -Real.log (QuantumGas.reducedPartition k n)/sizeScale n
  let m:=(c*sphereRate k+W)/2
  have left:c*sphereRate k<W:=(lt_div_iff₀ sp).mp hc
  have rm:m<W:=by dsimp [m];linarith only [left]
  have lm:c*sphereRate k<m:=by dsimp [m];linarith only [left]
  have qlim:Tendsto Q atTop (𝓝 (sphereRate k)):=QuantumGas.reduced_partition_large_N hk
  have work:=genuine_work_pressure_lower hk ha hb h w S rm
  filter_upwards [work,(qlim.const_mul c).eventually_lt_const lm,qlim.eventually_const_lt sp,
    eventually_gt_atTop (0:ℕ)] with n wl small pos hn
  have ord:c*Q n<Real.log ‖physicalHandle k p η (w n)‖/sizeScale n:=small.trans wl
  have eq:(Real.log ‖physicalHandle k p η (w n)‖/sizeScale n)/(Q n)=
      Real.log ‖physicalHandle k p η (w n)‖/(-Real.log (QuantumGas.reducedPartition k n)):=by
    unfold Q;field_simp [(scale_pos hn).ne']
  exact ((lt_div_iff₀ pos).mpr ord).trans_eq eq

theorem work_rate_over_sphere {k:ℕ} (hk:0<k) {p:Region} {η:ℝ} (h:Independent.allowed p η) :
    let D:=sortedD p η
    workRate p η k/sphereRate k=
      3*absoluteMassFormula D (price D)/(Real.pi*Real.sqrt 2)+
      residualPressure p/(2*supportRadius p η k*sphereRate k) := by
  let D:=sortedD p η
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  rw [explicit_radial_work_rate h hk]
  dsimp only;rw [add_div]
  congr 1
  · unfold sphereRate;rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp [(Real.sqrt_pos.mpr kp).ne',Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity]
  · ring

theorem genuine_strict_transport_over_round {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (w:∀n,Point n)
    (S:∀n,State p (levelTime k hk) η (w n)) :
    let D:=sortedD p η
    ∀ᶠ n:ℕ in atTop,3*absoluteMassFormula D (price D)/(Real.pi*Real.sqrt 2)<
      Real.log ‖physicalHandle k p η (w n)‖/(-Real.log (QuantumGas.reducedPartition k n)) := by
  dsimp only
  apply genuine_lower_over_round hk ha hb h w S
  rw [work_rate_over_sphere hk h]
  apply lt_add_of_pos_right
  have R:0<supportRadius p η k:=chart_pos _ _
  have P:=physical_sphere_rate_pos (show 0<(k:ℝ) by exact_mod_cast hk)
  exact div_pos (residual_pressure_pos ha hb) (mul_pos (mul_pos (by norm_num) R) P)

#print axioms genuine_strict_transport_over_round
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
