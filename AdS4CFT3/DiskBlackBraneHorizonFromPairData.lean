import AdS4CFT3.DiskBlackBraneIndependentPairConsistency

/-!
# Horizon redshift and Hawking temperature from the intersection peak

Within the planar neutral metric, the measured peak curvature K fixes
the local blackening f(T)=2TK. The Killing-time normalization is the
usual boundary one; the standard smooth Euclidean horizon prescription
T_H=−f'(z_h)/(4π) is stated explicitly as the temperature definition.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def probeBlackening (M z : ℝ) := 1-M*z^3
def probeHawkingTemperature (M zh : ℝ) := -deriv (probeBlackening M) zh/(4*π)

theorem probeBlackening_derivative (M z : ℝ) : HasDerivAt (probeBlackening M) (-(3*M*z^2)) z := by
  apply ((((hasDerivAt_id' z).fun_pow 3).const_mul M).const_sub 1).congr_deriv; ring

theorem horizon_temperature_factor {M zh : ℝ} (hp : 0<zh) (horizon : probeBlackening M zh=0) :
    probeHawkingTemperature M zh=3/(4*π*zh) := by
  have hz : M*zh^3=1 := by change 1-M*zh^3=0 at horizon; linarith
  rw [probeHawkingTemperature,(probeBlackening_derivative M zh).deriv,neg_neg]
  field_simp [hp.ne',pi_ne_zero]; nlinarith only [hz]

theorem horizon_from_measured_peak {M r R K zh : ℝ} (mp : 0<M) (hr : 0<r) (rR : r<R)
    (hp : 0<zh) (horizon : probeBlackening M zh=0)
    (data : Tendsto (fun d=>(capDepth M r-actualContactDepth M r R d)/(d-tipRadiusThreshold M r R)^2)
      (𝓝[≠] (tipRadiusThreshold M r R)) (𝓝 K)) :
    0<2*capDepth M r*K ∧ 2*capDepth M r*K<1 ∧
      (capDepth M r/zh)^3=1-2*capDepth M r*K ∧
      (4*π*capDepth M r*probeHawkingTemperature M zh/3)^3=1-2*capDepth M r*K := by
  let T := capDepth M r
  have tp : 0<T := capDepth_positive hr
  have E : K=tipPeakCurvature M r := tendsto_nhds_unique data (boundary_contact_depth_curvature mp.le hr rR)
  have B : 2*T*K=1-M*T^3 := E ▸ peak_dimensionless_response hr
  have k : 0<K := E ▸ peak_curvature_positive mp.le hr
  have hz : M*zh^3=1 := by change 1-M*zh^3=0 at horizon; linarith
  have Q : (T/zh)^3=1-2*T*K := by
    rw [B,sub_sub_cancel,div_pow]
    apply (div_eq_iff (pow_ne_zero 3 hp.ne')).mpr
    linear_combination -T^3*hz
  refine ⟨mul_pos (mul_pos (by norm_num) tp) k,?_,Q,?_⟩
  · change 2*T*K<1; rw [B]; linarith only [mul_pos mp (pow_pos tp 3)]
  · rw [horizon_temperature_factor hp horizon,←Q]
    congr 1; field_simp [hp.ne',pi_ne_zero]; rfl

#print axioms horizon_from_measured_peak
end AdS4CFT3.DiskThermal.BlackBrane
