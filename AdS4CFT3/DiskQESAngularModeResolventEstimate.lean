import AdS4CFT3.DiskQESAngularActualPhaseThirdFeedbackCubicEntropy

/-!
# Physical angular Jacobi resolvent coercivity and high-frequency decay

For positive integer angular frequency n, including the
exceptional n=1 Green normalization, the actual weighted
Jacobi energy is
E=∫[p u'²+n² w u²] with w=1/[t²(1−t²)]≥4.
The exact physical weak identity E=−∫j u and Young's
inequality imply E≤‖j‖²/(4 n²) and
‖u‖²≤‖j‖²/(16 n⁴), with no artificial endpoint
cutoff. These are true estimates for the compact-interior
continuous source used in the finite Fourier QES model
and provide an actual route to controlled infinite Fourier
limits, rather than summing unbounded modewise constants.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def radialL2Sq (f : ℝ→ℝ) := ∫t in (0:ℝ)..1,(f t)^2

def actualModeEnergy (n : ℕ) (u : ℝ→ℝ) := ∫t in (0:ℝ)..1,modeWeakPair n u u t

theorem disk_angular_weight_four {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    4≤angularWeight t := by
  have A:0<t^2*(1-t^2):=mul_pos (sq_pos_of_pos T.1) (ang_pos T)
  unfold angularWeight ang
  apply (le_div_iff₀ A).mpr
  nlinarith only [sq_nonneg (2*t^2-1)]

theorem physical_mode_radial_l2_integrable {n : ℕ} {f u : ℝ→ℝ}
    (S : MixedPhysicalModeResponse n f u):
    IntervalIntegrable (fun t=>(u t)^2) volume 0 1 :=
  (S.heightCont.pow 2).intervalIntegrable_of_Icc zero_le_one

theorem mode_energy_pointwise_coercive (n : ℕ) (u : ℝ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    4*(n:ℝ)^2*u t^2≤modeWeakPair n u u t := by
  have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
  have W:=disk_angular_weight_four T
  have A:=mul_le_mul_of_nonneg_right W (mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (u t)))
  have B:=mul_nonneg P (sq_nonneg (deriv u t))
  unfold modeWeakPair
  nlinarith only [A,B]

theorem actual_mode_energy_coercivity {n : ℕ} {f u : ℝ→ℝ} (S : MixedPhysicalModeResponse n f u):
    4*(n:ℝ)^2*radialL2Sq u≤actualModeEnergy n u := by
  have A:=physical_mode_radial_energy_integrable S
  have B:=physical_mode_radial_l2_integrable S
  unfold radialL2Sq actualModeEnergy
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (B.const_mul _) A
  intro t T
  exact mode_energy_pointwise_coercive n u T

theorem radial_l2_sq_nonneg (u : ℝ→ℝ):0≤radialL2Sq u := by
  unfold radialL2Sq
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _=>sq_nonneg (u t))

theorem actual_positive_mode_energy_identity {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j):
    actualModeEnergy n (positiveLeadingResponse n j)+∫t in (0:ℝ)..1,j t*positiveLeadingResponse n j t=0 := by
  have S:=(actual_positive_leading_mode N J).physical
  exact positive_mode_radial_weak N J S (physical_mode_radial_energy_integrable S)

theorem mode_young_source_bound {n : ℕ} (N : 0<n) (j u : ℝ):
    -(j*u)≤j^2/(8*(n:ℝ)^2)+2*(n:ℝ)^2*u^2 := by
  have N0:0<(n:ℝ):=by exact_mod_cast N
  have A:0<8*(n:ℝ)^2:=by positivity
  have B:=sq_nonneg (j+4*(n:ℝ)^2*u)
  have L:0≤(j+4*(n:ℝ)^2*u)^2/(8*(n:ℝ)^2):=div_nonneg B A.le
  have E:(j+4*(n:ℝ)^2*u)^2/(8*(n:ℝ)^2)=j*u+j^2/(8*(n:ℝ)^2)+2*(n:ℝ)^2*u^2:=by
    field_simp [N0.ne'];ring
  rw [E] at L
  linarith only [L]

theorem mode_resolvent_energy_bound {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j):
    actualModeEnergy n (positiveLeadingResponse n j)≤radialL2Sq j/(4*(n:ℝ)^2) := by
  let u:=positiveLeadingResponse n j
  let c:= (n:ℝ)^2
  have c0:0<c:=sq_pos_of_pos (by exact_mod_cast N)
  have S:=(actual_positive_leading_mode N J).physical
  have I:=physical_mode_radial_l2_integrable S
  have J0:IntervalIntegrable (fun t=>j t^2) volume 0 1:=(J.continuous.pow 2).intervalIntegrable _ _
  have F:IntervalIntegrable (fun t=> -(j t*u t)) volume 0 1:=
    ((J.continuous.continuousOn.mul S.heightCont).intervalIntegrable_of_Icc zero_le_one).neg
  have A:-(∫t in (0:ℝ)..1,j t*u t)≤radialL2Sq j/(8*c)+2*c*radialL2Sq u:=by
    unfold radialL2Sq
    rw [←intervalIntegral.integral_neg,←intervalIntegral.integral_div,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add (J0.div_const _) (I.const_mul _)]
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one F ((J0.div_const _).add (I.const_mul _))
    intro t T
    exact mode_young_source_bound N (j t) (u t)
  have B:=actual_positive_mode_energy_identity N J
  have C:=actual_mode_energy_coercivity S
  change actualModeEnergy n u+(∫t in (0:ℝ)..1,j t*u t)=0 at B
  change 4*c*radialL2Sq u≤actualModeEnergy n u at C
  have D:actualModeEnergy n u≤2*(radialL2Sq j/(8*c)):=by linarith only [A,B,C]
  change actualModeEnergy n u≤radialL2Sq j/(4*c)
  exact D.trans_eq (by ring)

theorem mode_resolvent_height_l2_bound {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j):
    radialL2Sq (positiveLeadingResponse n j)≤radialL2Sq j/(16*(n:ℝ)^4) := by
  let u:=positiveLeadingResponse n j
  have S:=(actual_positive_leading_mode N J).physical
  have A:=actual_mode_energy_coercivity S
  have B:=mode_resolvent_energy_bound N J
  have C:0<(n:ℝ):=by exact_mod_cast N
  have D:0<4*(n:ℝ)^2:=by positivity
  have E:radialL2Sq u≤(radialL2Sq j/(4*(n:ℝ)^2))/(4*(n:ℝ)^2):=
    (le_div_iff₀ D).mpr (by linarith only [A,B])
  exact E.trans_eq (by ring)

#print axioms disk_angular_weight_four
#print axioms mode_resolvent_energy_bound
#print axioms mode_resolvent_height_l2_bound
end AdS4CFT3.DiskQES.Angular
