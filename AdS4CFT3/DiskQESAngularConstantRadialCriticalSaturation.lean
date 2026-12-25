import AdS4CFT3.DiskQESAngularGeneralRadialStateCurrent

/-!
# Sharp constant radial-source physical saturation threshold

For a genuine constant radial state source F=M, the
saturation fraction of its tail current is
  (ε M)^2 t^4(1−t)/(1+t).
Its exact global peak occurs at a=(√17−1)/4. A
polynomial factorization of the difference from the
peak proves the sharp bound on the complete physical
chart. Thus the natural current is uniformly
subcritical precisely for (εM)^2 C<1, with
C=a^4(1−a)/(1+a)≈0.04575, a substantially larger
true state-amplitude range than ε|M|<1.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)):=by infer_instance

def constantRadialPeakDepth:ℝ:=(sqrt 17-1)/4

def constantRadialSaturationShape (t : ℝ):ℝ:=t^4*(1-t)/(1+t)

def constantRadialPeakCapacity:ℝ:=constantRadialSaturationShape constantRadialPeakDepth

theorem constant_radial_peak_depth_eq : 2*constantRadialPeakDepth^2+constantRadialPeakDepth-2=0 := by
  unfold constantRadialPeakDepth
  have Q:sqrt 17^2=(17:ℝ):=sq_sqrt (by norm_num)
  nlinarith only [Q]

theorem constant_radial_peak_depth_bounds : (3:ℝ)/4<constantRadialPeakDepth ∧ constantRadialPeakDepth<1 := by
  unfold constantRadialPeakDepth
  have A:4<sqrt 17:=by
    apply (sq_lt_sq₀ (by norm_num : (0:ℝ)≤4) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by norm_num)]
    norm_num
  have B:sqrt 17<5:=by
    apply (sq_lt_sq₀ (sqrt_nonneg _) (by norm_num : (0:ℝ)≤5)).mp
    rw [sq_sqrt (by norm_num)]
    norm_num
  exact ⟨by linarith only [A],by linarith only [B]⟩

theorem constant_radial_peak_capacity_pos : 0<constantRadialPeakCapacity := by
  obtain ⟨A,B⟩:=constant_radial_peak_depth_bounds
  unfold constantRadialPeakCapacity constantRadialSaturationShape
  have P:0<constantRadialPeakDepth:=by linarith only [A]
  exact div_pos (mul_pos (pow_pos P _) (sub_pos.mpr B)) (by positivity)

theorem constant_radial_peak_factorization (t : ℝ):
    constantRadialPeakCapacity*(1+t)-t^4*(1-t)=
      (t-constantRadialPeakDepth)^2*
      (t^3+(2*constantRadialPeakDepth-1)*t^2+
        (3*constantRadialPeakDepth^2-2*constantRadialPeakDepth)*t+
        (4*constantRadialPeakDepth^3-3*constantRadialPeakDepth^2)) := by
  let a:=constantRadialPeakDepth
  let C:=constantRadialPeakCapacity
  have A:2*a^2+a-2=0:=constant_radial_peak_depth_eq
  have P:0<a:=by linarith only [constant_radial_peak_depth_bounds.1]
  have B:C=a^4*(4*a-3):=by
    change a^4*(1-a)/(1+a)=_
    apply (div_eq_iff (show 0<1+a by positivity).ne').mpr
    linear_combination -2*a^4*A
  have D:C=a^3*(4-5*a):=by
    rw [B]
    linear_combination 2*a^3*A
  change C*(1+t)-t^4*(1-t)=
    (t-a)^2*(t^3+(2*a-1)*t^2+(3*a^2-2*a)*t+(4*a^3-3*a^2))
  linear_combination B+t*D

theorem constant_radial_saturation_shape_max {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    constantRadialSaturationShape t≤constantRadialPeakCapacity := by
  let a:=constantRadialPeakDepth
  have A:(3:ℝ)/4<a:=constant_radial_peak_depth_bounds.1
  have P:0<a:=by linarith only [A]
  have B:0≤2*a-1:=by linarith only [A]
  have C:0≤3*a^2-2*a:=by nlinarith only [mul_nonneg P.le (show 0≤3*a-2 by linarith only [A])]
  have D:0≤4*a^3-3*a^2:=by nlinarith only [mul_nonneg (sq_nonneg a) (show 0≤4*a-3 by linarith only [A])]
  have N:0≤(t-a)^2*(t^3+(2*a-1)*t^2+(3*a^2-2*a)*t+(4*a^3-3*a^2)):=
    mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (add_nonneg (pow_nonneg T.1 3)
      (mul_nonneg B (sq_nonneg t))) (mul_nonneg C T.1)) D)
  change 0≤(t-constantRadialPeakDepth)^2* _ at N
  rw [←constant_radial_peak_factorization] at N
  unfold constantRadialSaturationShape
  exact (div_le_iff₀ (by linarith only [T.1])).mpr (by linarith only [N])

theorem prescribed_constant_radial_source (M : ℝ):PrescribedRadialAffineSource (fun _=>M):=
  ⟨memLp_const _,measurable_const,fun _ _=>continuousAt_const⟩

theorem constant_radial_tail_current (eps M t : ℝ):
    radialAffineStateCurrent eps (fun _=>M) t= -eps*M*(1-t) := by
  unfold radialAffineStateCurrent
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem constant_radial_gap_exact (eps M : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    exactRadialCurrentGap t (radialAffineStateCurrent eps (fun _=>M) t)=
      1-(eps*M)^2*constantRadialSaturationShape t := by
  rw [constant_radial_tail_current]
  unfold exactRadialCurrentGap constantRadialSaturationShape radialWeight ang
  have A:0<1-t^2:=ang_pos T
  have B:0<1+t:=by linarith only [T.1]
  field_simp [T.1.ne',A.ne',B.ne']
  ring

theorem constant_radial_uniform_gap_iff (eps M : ℝ):
    (∃δ>0,∀t∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap t (radialAffineStateCurrent eps (fun _=>M) t))↔
      (eps*M)^2*constantRadialPeakCapacity<1 := by
  constructor
  · rintro ⟨δ,D,G⟩
    have A:constantRadialPeakDepth∈Ioo (0:ℝ) 1:=
      ⟨by linarith only [constant_radial_peak_depth_bounds.1],constant_radial_peak_depth_bounds.2⟩
    have B:=G _ A
    rw [constant_radial_gap_exact eps M A] at B
    change δ≤1-(eps*M)^2*constantRadialPeakCapacity at B
    linarith only [B,D]
  · intro A
    refine ⟨1-(eps*M)^2*constantRadialPeakCapacity,sub_pos.mpr A,?_⟩
    intro t T
    rw [constant_radial_gap_exact eps M T]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (constant_radial_saturation_shape_max (Ioo_subset_Icc_self T)) (sq_nonneg _)) 1

#print axioms constant_radial_saturation_shape_max
#print axioms constant_radial_uniform_gap_iff
end AdS4CFT3.DiskQES.Angular
