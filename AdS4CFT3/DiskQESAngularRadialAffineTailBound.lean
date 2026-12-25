import AdS4CFT3.DiskQESAngularExactRadialFluxInverse
import AdS4CFT3.DiskQESAngularStateZeroModeHeightBound

/-!
# Small actual radial L² state source controls nonlinear flux saturation
The natural radial current of an actual prescribed affine
state force is its negative tail integral (including ε).
Cauchy-Schwarz on the actual physical radial tail produces
the true factor sqrt(1−t), just enough to control the
degenerate axis. A source with ε‖F‖₂<1 stays uniformly
below nonlinear current saturation throughout the actual
interior chart, including both endpoints.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def radialAffineStateCurrent (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):ℝ :=
  -eps*(∫s in t..1,F s)

def radialAffineSourceNorm (F : ℝ→ℝ):ℝ :=
  sqrt (∫s in Ioo (0:ℝ) 1,F s^2)

def radialAffineSmallSourceGap (eps : ℝ) (F : ℝ→ℝ):ℝ :=
  1-(eps*radialAffineSourceNorm F)^2

theorem radial_affine_source_norm_nonneg (F : ℝ→ℝ):0≤radialAffineSourceNorm F:=sqrt_nonneg _

theorem radial_affine_small_source_gap_pos {eps : ℝ} {F : ℝ→ℝ}
    (E : 0≤eps) (S : eps*radialAffineSourceNorm F<1):
    0<radialAffineSmallSourceGap eps F := by
  have N:=mul_nonneg E (radial_affine_source_norm_nonneg F)
  unfold radialAffineSmallSourceGap
  nlinarith only [mul_pos (sub_pos.mpr S) (show 0<1+eps*radialAffineSourceNorm F by positivity)]

theorem radial_affine_current_tail_bound {eps : ℝ} {F : ℝ→ℝ} (E : 0≤eps)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    |radialAffineStateCurrent eps F t|≤eps*radialAffineSourceNorm F*sqrt (1-t) := by
  unfold radialAffineStateCurrent radialAffineSourceNorm
  rw [abs_mul,abs_neg,abs_of_nonneg E]
  exact (mul_le_mul_of_nonneg_left (physical_state_tail_source_l2_bound F0 T) E).trans_eq (by ring)

theorem radial_affine_current_energy_bound {eps : ℝ} {F : ℝ→ℝ} (E : 0≤eps)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (radialAffineStateCurrent eps F t)^2/radialWeight t≤(eps*radialAffineSourceNorm F)^2*t^2 := by
  let a:=eps*radialAffineSourceNorm F
  have A0:0≤a:=mul_nonneg E (radial_affine_source_norm_nonneg F)
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have C:=radial_affine_current_tail_bound E F0 T
  have Z:= (sq_le_sq₀ (abs_nonneg _) (mul_nonneg A0 (sqrt_nonneg _))).mpr C
  rw [sq_abs,mul_pow,sq_sqrt (sub_nonneg.mpr T.2.le)] at Z
  have K:radialWeight t*t^2=(1-t)*(1+t):=by
    unfold radialWeight ang
    field_simp [T.1.ne'] <;>ring
  apply (div_le_iff₀ P).mpr
  have Y: a^2*(1-t)≤ a^2*((1-t)*(1+t)):=by
    nlinarith only [mul_nonneg (sq_nonneg a) (mul_nonneg (sub_nonneg.mpr T.2.le) T.1.le)]
  change (radialAffineStateCurrent eps F t)^2≤a^2*t^2*radialWeight t
  rw [show a^2*t^2*radialWeight t=a^2*(radialWeight t*t^2) by ring,K]
  exact Z.trans Y

theorem radial_affine_current_uniform_gap {eps : ℝ} {F : ℝ→ℝ} (E : 0≤eps)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radialAffineSmallSourceGap eps F≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t) := by
  let a:=eps*radialAffineSourceNorm F
  have A:=radial_affine_current_energy_bound E F0 T
  have K:t^2≤1:=pow_le_one₀ T.1.le T.2.le
  have Q:t^4≤1:=pow_le_one₀ T.1.le T.2.le
  change (radialAffineStateCurrent eps F t)^2/radialWeight t≤a^2*t^2 at A
  have X:=mul_le_mul_of_nonneg_left A (sq_nonneg t)
  have X0:t^2*(radialAffineStateCurrent eps F t)^2/radialWeight t≤a^2*t^4:=by
    rw [mul_div_assoc]
    exact X.trans_eq (by ring)
  have Y:a^2*t^4≤a^2:=by simpa using mul_le_mul_of_nonneg_left Q (sq_nonneg a)
  change 1-a^2≤1-t^2*(radialAffineStateCurrent eps F t)^2/radialWeight t
  exact sub_le_sub_left (X0.trans Y) 1

#print axioms radial_affine_current_uniform_gap
#print axioms radial_affine_current_energy_bound
end AdS4CFT3.DiskQES.Angular
