import AdS4CFT3.DiskQESAngularPhysicalSignedModeEnergy
import AdS4CFT3.DiskQESAngularInfiniteCubicModeCompleteEndpoints

/-!
# Physical Parseval density equals actual strong cosine/sine modal energy
For a positive frequency, the actual measured weighted
gradient cosine/sine moments are exactly the true p½-weighted
radial derivatives of the corresponding real classical
height modes, and ±q w½ times their true height.
The angular sign follows from genuine full-period weak
integration by parts, not an assumed derivative of an
infinite Fourier series. This identifies every positive
signed Parseval energy contribution with the actual
classical mode pair, including both radial and angular
physical terms.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_sin_quarter_phase_neg_cos (z : ℝ×ℝ→ℝ) (q : ℕ):
    weakPointwiseSinMoment z q (0-π/2)=fun t=> -weakPointwiseCosMoment z q 0 t := by
  funext t
  unfold weakPointwiseSinMoment weakPointwiseCosMoment
  rw [←integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun φ=>by
    change z (t,φ)*sin ((q:ℝ)*φ+(0-π/2))= -(z (t,φ)*cos ((q:ℝ)*φ+0))
    rw [zero_sub,←sub_eq_add_neg,sin_sub_pi_div_two,add_zero,mul_neg]

def physicalClassicalModeDensity (q : ℕ) (v : ℝ→ℝ) (t : ℝ) :=
  radialWeight t*(deriv v t)^2+(q:ℝ)^2*angularWeight t*(v t)^2

theorem actual_classical_mode_pair_parseval_density {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert}
    (U : u∈periodicPhysicalClosure H P) (q : ℕ) {v w : ℝ→ℝ}
    (V : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment
      (physicalClosureHeight H (periodic_gradient_closure_le H P U)) q 0)
    (W : w=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment
      (physicalClosureHeight H (periodic_gradient_closure_le H P U)) q (0-π/2))
    (VD : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q 0)
    (WD : deriv w=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q (0-π/2)):
    (fun t=>physicalSignedMomentDensity (u 0) (q:ℤ) t+physicalSignedMomentDensity (u 1) (q:ℤ) t)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      fun t=>physicalClassicalModeDensity q v t+physicalClassicalModeDensity q w t := by
  have C:=actual_periodic_angular_moment_ae H P U q 0
  have D:=actual_periodic_angular_moment_ae H P U q (0-π/2)
  filter_upwards [V,W,VD,WD,C,D,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ET FT DT ST AT CT T
  have PR:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
  have PW:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
  have R0:weakPointwiseCosMoment (u 0) q 0 t=sqrt (radialWeight t)*deriv v t :=by
    rw [weighted_radial_cos_moment_eq u q 0 t T,DT]
  have R1:weakPointwiseSinMoment (u 0) q 0 t=sqrt (radialWeight t)*deriv w t:=by
    rw [actual_global_sin_moment_eq_cos,weighted_radial_cos_moment_eq u q (0-π/2) t T,ST]
  have A0:weakPointwiseSinMoment (u 1) q 0 t= -(q:ℝ)*sqrt (angularWeight t)*v t:=by
    rw [weighted_angular_sin_moment_eq u q 0 t T,AT,ET]
    ring
  have A1:weakPointwiseCosMoment (u 1) q 0 t=(q:ℝ)*sqrt (angularWeight t)*w t:=by
    have L:=weighted_angular_sin_moment_eq u q (0-π/2) t T
    rw [actual_sin_quarter_phase_neg_cos (u 1) q,CT,←FT] at L
    change -weakPointwiseCosMoment (u 1) q 0 t=sqrt (angularWeight t)*(-(q:ℝ)*w t) at L
    linear_combination -L
  rw [physical_signed_density_nat,physical_signed_density_nat]
  change (weakPointwiseCosMoment (u 0) q 0 t)^2+(weakPointwiseSinMoment (u 0) q 0 t)^2+
      ((weakPointwiseCosMoment (u 1) q 0 t)^2+(weakPointwiseSinMoment (u 1) q 0 t)^2)=_
  rw [R0,R1,A0,A1]
  unfold physicalClassicalModeDensity
  simp only [mul_pow,neg_sq,sq_sqrt PR,sq_sqrt PW]
  ring

theorem actual_classical_mode_pair_signed_energy {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert}
    (U : u∈periodicPhysicalClosure H P) (q : ℕ) {v w : ℝ→ℝ}
    (V : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment
      (physicalClosureHeight H (periodic_gradient_closure_le H P U)) q 0)
    (W : w=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment
      (physicalClosureHeight H (periodic_gradient_closure_le H P U)) q (0-π/2))
    (VD : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q 0)
    (WD : deriv w=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q (0-π/2)):
    physicalSignedWeakModeEnergy u (q:ℤ)=(1/(4*π))*(∫t in Ioo (0:ℝ) 1,
      physicalClassicalModeDensity q v t+physicalClassicalModeDensity q w t) := by
  unfold physicalSignedWeakModeEnergy
  rw [integral_congr_ae (actual_classical_mode_pair_parseval_density H P U q V W VD WD)]

#print axioms actual_classical_mode_pair_signed_energy
end AdS4CFT3.DiskQES.Angular
