import AdS4CFT3.DiskQESAngularPhysicalSignedModeEnergy

/-!
# True differentiated source moments with physical angular periodicity
An actual angular C¹ source with full-circle periodicity
has derivative Fourier moments given by the classical
frequency factors. If the actual angular derivative is
L² on the physical weighted chart, its genuine product
Parseval norm controls the countable q²-weighted source
moment energy. This is a sufficient physical Sobolev
regularity input for stronger corrected UV reconstruction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualAngularDerivative (z : ℝ×ℝ→ℝ) (x : ℝ×ℝ) :=
  deriv (fun φ=>z (x.1,φ)) x.2

structure PhysicalAngularSourceRegularity (z : ℝ×ℝ→ℝ) : Prop where
  angularC1 : ∀t∈Ioo (0:ℝ) 1,ContDiff ℝ 1 (fun φ=>z (t,φ))
  periodic : ∀t∈Ioo (0:ℝ) 1,∀φ,z (t,φ+2*π)=z (t,φ)
  derivativeL2 : MemLp (actualAngularDerivative z) 2 diskMeasure

theorem actual_source_derivative_cos_moment {z : ℝ×ℝ→ℝ} (H : PhysicalAngularSourceRegularity z)
    (q : ℕ) (β : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    weakPointwiseCosMoment (actualAngularDerivative z) q β t=(q:ℝ)*weakPointwiseSinMoment z q β t := by
  let f:=fun φ=>z (t,φ)
  let c:=fun φ:ℝ=>cos ((q:ℝ)*φ+β)
  let s:=fun φ:ℝ=>sin ((q:ℝ)*φ+β)
  have F:=H.angularC1 t T
  have D (φ : ℝ):HasDerivAt (fun x=>f x*c x) (deriv f φ*c φ-f φ*((q:ℝ)*s φ)) φ:=by
    apply ((F.differentiable (by norm_num) φ).hasDerivAt.mul (((hasDerivAt_id' φ).const_mul (q:ℝ)).add_const β).cos).congr_deriv
    unfold c s
    ring
  have C0:Continuous (fun φ=>deriv f φ*c φ):=(F.continuous_deriv le_rfl).mul (by unfold c;fun_prop)
  have C1:Continuous (fun φ=>f φ*((q:ℝ)*s φ)):=F.continuous.mul (by unfold s;fun_prop)
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _=>D φ) ((C0.sub C1).intervalIntegrable (0:ℝ) (2*π))
  have Z:f (2*π)=f 0:=by simpa [f] using H.periodic t T 0
  have K:c (2*π)=c 0:=by
    unfold c
    rw [show (q:ℝ)*(2*π)+β=(q:ℝ)*0+β+(q:ℝ)*(2*π) by ring,cos_add_nat_mul_two_pi]
  rw [Z,K,sub_self,intervalIntegral.integral_sub (C0.intervalIntegrable _ _) (C1.intervalIntegrable _ _)] at E
  have X:(fun φ=>f φ*((q:ℝ)*s φ))=fun φ=>(q:ℝ)*(f φ*s φ):=by funext φ;ring
  rw [X,intervalIntegral.integral_const_mul] at E
  unfold weakPointwiseCosMoment weakPointwiseSinMoment
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π),←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  exact sub_eq_zero.mp E

theorem actual_source_derivative_sin_moment {z : ℝ×ℝ→ℝ} (H : PhysicalAngularSourceRegularity z)
    (q : ℕ) (β : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    weakPointwiseSinMoment (actualAngularDerivative z) q β t=-(q:ℝ)*weakPointwiseCosMoment z q β t := by
  rw [actual_global_sin_moment_eq_cos,actual_source_derivative_cos_moment H q (β-π/2) T]
  have X:weakPointwiseSinMoment z q (β-π/2) t= -weakPointwiseCosMoment z q β t:=by
    unfold weakPointwiseSinMoment weakPointwiseCosMoment
    rw [←integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun φ=>by
      change z (t,φ)*sin ((q:ℝ)*φ+(β-π/2))= -(z (t,φ)*cos ((q:ℝ)*φ+β))
      rw [show (q:ℝ)*φ+(β-π/2)=(q:ℝ)*φ+β-π/2 by ring,sin_sub_pi_div_two,mul_neg]
  rw [X]
  ring

theorem actual_source_derivative_signed_density {z : ℝ×ℝ→ℝ} (H : PhysicalAngularSourceRegularity z)
    (q : ℕ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    physicalSignedMomentDensity (actualAngularDerivative z) (q:ℤ) t=
      (q:ℝ)^2*physicalSignedMomentDensity z (q:ℤ) t := by
  rw [physical_signed_density_nat,physical_signed_density_nat]
  dsimp only
  rw [actual_source_derivative_cos_moment H q 0 T,actual_source_derivative_sin_moment H q 0 T]
  ring

theorem actual_source_angular_spectral_energy_summable {z : ℝ×ℝ→ℝ} (H : PhysicalAngularSourceRegularity z):
    Summable (fun q:ℕ+=>(q.val:ℝ)^2*(∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity z (q.val:ℤ) t)) := by
  have S:Summable (fun q:ℕ+=>∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity
      (actualAngularDerivative z) (q.val:ℤ) t):=(actual_physical_product_parseval H.derivativeL2).summable.comp_injective
      (fun i j E=>Subtype.ext (Int.ofNat.inj E))
  apply S.congr
  intro q
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  exact actual_source_derivative_signed_density H q.val T

#print axioms actual_source_angular_spectral_energy_summable
end AdS4CFT3.DiskQES.Angular
