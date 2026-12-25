import AdS4CFT3.TwistedFlavorRadialWorkQuadrature
import AdS4CFT3.TwistedUniversal
/-!
# Comparison against the original round three-sphere matrix integral

The independently evaluated candidate handle coefficient is normalized
by the *proved matrix-integral* sphere free energy, at every positive
integer level. The continuum ratio has no residual CS-level dependence.
Transfer to the genuine finite genus-three handle at split flavor is
explicitly conditional on the off-diagonal disk criterion, not a new
claim about a localized sum. The radial-work lower bound is also made
explicit without unevaluated integrals.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Filter MeasureTheory FlavorCertificate Independent Baryonic Chamber Chamber.Homotopy
open AdS4CFT3.Twisted
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def sphereRate (k:ℝ) : ℝ := Real.pi/3*Real.sqrt (2*k)
def normalizedHandleShape (D:Charges) : ℝ := Real.sqrt D.prod*inverseChargeSum D/Real.pi

theorem physical_sphere_rate_pos {k:ℝ} (hk:0<k) : 0<sphereRate k := by
  unfold sphereRate;positivity

theorem coefficient_over_sphere {D:Charges} (H:D.positive) {k:ℝ} (hk:0<k) :
    predictedHandleCoefficient D k/sphereRate k=normalizedHandleShape D := by
  have kp:Real.sqrt k≠0:=(Real.sqrt_pos.mpr hk).ne'
  have sp:Real.sqrt 2≠0:=by positivity
  unfold predictedHandleCoefficient sphereRate normalizedHandleShape price
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  field_simp [Real.pi_ne_zero,kp,sp] <;>ring

theorem round_equal_shape {d:ℝ} (hd:0<d) :
    normalizedHandleShape (equalCharges d)=4*d/Real.pi := by
  unfold normalizedHandleShape inverseChargeSum equalCharges Charges.prod;dsimp only
  rw [show d*d*d*d=(d^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  field_simp [hd.ne',Real.pi_ne_zero];ring

theorem round_superconformal_shape : normalizedHandleShape (equalCharges (Real.pi/2))=2 := by
  rw [round_equal_shape (by positivity)];field_simp [Real.pi_ne_zero];ring

/-- The result is a physical matrix integral, not an abstract Weyl density
on the right of the ratio. The numerator here is a continuum prediction. -/
theorem predicted_over_round_matrix {D:Charges} (H:D.positive) {k:ℕ} (hk:0<k) :
    Tendsto (fun n:ℕ=>predictedHandleCoefficient D k*sizeScale n/
      (-Real.log (QuantumGas.reducedPartition k n))) atTop (𝓝 (normalizedHandleShape D)) := by
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have S:Tendsto (fun n=> -Real.log (QuantumGas.reducedPartition k n)/sizeScale n) atTop
      (𝓝 (sphereRate k)):=QuantumGas.reduced_partition_large_N hk
  have lim:=tendsto_const_nhds (x:=predictedHandleCoefficient D k) |>.div S (physical_sphere_rate_pos kp).ne'
  rw [coefficient_over_sphere H kp] at lim
  apply lim.congr;intro n;dsimp only [Pi.div_apply]
  simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

/-- The original handle normalized to an independent original gauge-theory
partition function, under only the precisely specified local criterion. -/
theorem genuine_handle_over_round_of_rows {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (w:∀n,Point n)
    (S:∀n,State p (levelTime k hk) η (w n))
    (rows:Tendsto (fun n=>signedRowDefect p η k (w n)) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>Real.log ‖physicalHandle k p η (w n)‖/
      (-Real.log (QuantumGas.reducedPartition k n))) atTop (𝓝 (normalizedHandleShape (sortedD p η))) := by
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have L:=(original_coefficient_iff_local_rows hk ha hb h w S).mpr rows
  have Q:Tendsto (fun n=> -Real.log (QuantumGas.reducedPartition k n)/sizeScale n) atTop
      (𝓝 (sphereRate k)):=QuantumGas.reduced_partition_large_N hk
  have lim:=L.div Q (physical_sphere_rate_pos kp).ne'
  rw [coefficient_over_sphere (sorted_pos h) kp] at lim
  apply lim.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp only [Pi.div_apply];field_simp [(scale_pos hn).ne']

/-- Fully explicit lower bound at split flavors, algebraic up to the
chemical trigonometric constant. No numerical moment integral remains. -/
theorem explicit_radial_work_rate {p:Region} {η:ℝ} {k:ℕ} (h:Independent.allowed p η) (hk:0<k) :
    let D:=sortedD p η
    workRate p η k=Real.sqrt k*absoluteMassFormula D (price D)+residualPressure p/(2*supportRadius p η k) := by
  dsimp only [workRate]
  rw [level_radial_work (sorted_pos h) (sorted_order p η) (show 0<(k:ℝ) by exact_mod_cast hk)]

#print axioms predicted_over_round_matrix
#print axioms genuine_handle_over_round_of_rows
#print axioms explicit_radial_work_rate
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
