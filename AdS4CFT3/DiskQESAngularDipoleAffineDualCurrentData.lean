import AdS4CFT3.DiskQESAngularCompactPhysicalDualCurrent
import AdS4CFT3.DiskQESAngularCompactDipoleHeightNonzero

/-!
# Actual dual current for an independently prescribed compact dipole state
The physical angular current K(t,φ)=β b(t) sin φ and
radial current J=0 have compact interior support.
Their genuine divergence is β b(t)cosφ, the specified
dipole source rather than a manufactured graph's
nonlinear divergence. They have genuine weighted L²
components, continuous divergence, and periodicity.
For |β|≤1 the weighted current is subcritical
(or closed-admissible at the estimated bound).
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def compactDipoleDualRadialCurrent (_t _φ : ℝ):ℝ:=0

def compactDipoleDualAngularCurrent (β t φ : ℝ):ℝ:=β*compactDipoleBump t*sin φ

theorem compact_dipole_bump_support {t : ℝ} (T : t∉Ioo (1/8:ℝ) (7/8:ℝ)):
    compactDipoleBump t=0 := by
  have B:=compact_dipole_chart_support 1 (t,0) (fun X=>T ⟨by linarith only [X.1],by linarith only [X.2]⟩)
  unfold compactDipoleChart at B
  simpa only [one_mul,cos_zero,mul_one] using B

theorem compact_dipole_dual_radial_div :
    compactCurrentRadialDiv compactDipoleDualRadialCurrent=fun _=>0 := by
  funext x
  unfold compactCurrentRadialDiv compactDipoleDualRadialCurrent
  rw [deriv_const]

theorem compact_dipole_dual_angular_div (β : ℝ):
    compactCurrentAngularDiv (compactDipoleDualAngularCurrent β)=compactDipoleChart β := by
  funext x
  unfold compactCurrentAngularDiv compactDipoleDualAngularCurrent compactDipoleChart
  exact ((hasDerivAt_sin x.2).const_mul (β*compactDipoleBump x.1)).deriv

theorem compact_dipole_dual_angular_current_abs_bound (β t φ : ℝ):
    |compactDipoleDualAngularCurrent β t φ|≤|β| := by
  unfold compactDipoleDualAngularCurrent
  rw [abs_mul,abs_mul,abs_of_nonneg compactDipoleBump.nonneg]
  have B:|β| *compactDipoleBump t≤|β|:=
    (mul_le_mul_of_nonneg_left compactDipoleBump.le_one (abs_nonneg β)).trans_eq (mul_one _)
  have A:|sin φ|≤1:=abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
  exact (mul_le_mul_of_nonneg_left A (mul_nonneg (abs_nonneg β) compactDipoleBump.nonneg)).trans_eq
    (mul_one _) |>.trans B

theorem actual_angular_weight_at_least_one {t : ℝ} (T : t∈Ioo (0:ℝ) 1):1≤angularWeight t := by
  have A:0<ang t:=ang_pos T
  have B:t^2≤1:=by nlinarith only [mul_nonneg T.1.le (sub_nonneg.mpr T.2.le)]
  have C:ang t≤1:=by unfold ang; nlinarith only [sq_nonneg t]
  unfold angularWeight
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos T.1) A)).mpr
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right B A.le).trans (by simpa only [one_mul] using C)

theorem compact_dipole_dual_angular_weighted_memLp (β : ℝ):
    MemLp (fun x:ℝ×ℝ=>compactDipoleDualAngularCurrent β x.1 x.2/sqrt (angularWeight x.1)) 2 diskMeasure := by
  have C:Continuous (fun x:ℝ×ℝ=>compactDipoleDualAngularCurrent β x.1 x.2):=
    ((continuous_const.mul (compactDipoleBump.continuous.comp continuous_fst)).mul (continuous_sin.comp continuous_snd))
  have M:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
  apply (memLp_const |β|).mono' (C.measurable.div (continuous_sqrt.measurable.comp M)).aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have B:1≤sqrt (angularWeight x.1):=by
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (actual_angular_weight_at_least_one X)
  change ‖compactDipoleDualAngularCurrent β x.1 x.2/sqrt (angularWeight x.1)‖≤|β|
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans_le B)]
  exact (div_le_self (abs_nonneg _) B).trans (compact_dipole_dual_angular_current_abs_bound β x.1 x.2)

theorem actual_compact_dipole_dual_current_data (β : ℝ):
    CompactPhysicalCurrentData (1/8:ℝ) (7/8:ℝ) compactDipoleDualRadialCurrent (compactDipoleDualAngularCurrent β) := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    compact_dipole_dual_angular_weighted_memLp β,?_,?_⟩
  · intro t φ
    exact differentiableAt_const _
  · intro t φ
    exact ((hasDerivAt_sin φ).const_mul (β*compactDipoleBump t)).differentiableAt
  · rw [compact_dipole_dual_radial_div]
    exact continuous_const
  · rw [compact_dipole_dual_angular_div]
    exact (compact_dipole_chart_contDiff β).continuous
  · intro t φ
    unfold compactDipoleDualAngularCurrent
    rw [sin_add_two_pi]
  · intro t T φ
    rfl
  · intro t T φ
    unfold compactDipoleDualAngularCurrent
    rw [compact_dipole_bump_support T,mul_zero,zero_mul]
  · intro x X
    rw [compact_dipole_dual_radial_div]
  · intro x X
    rw [compact_dipole_dual_angular_div]
    unfold compactDipoleChart
    rw [compact_dipole_bump_support X,mul_zero,zero_mul]
  · have E:(fun x:ℝ×ℝ=>compactDipoleDualRadialCurrent x.1 x.2/sqrt (radialWeight x.1))=fun _=>0:=by
      funext x
      unfold compactDipoleDualRadialCurrent
      rw [zero_div]
    rw [E]
    exact memLp_const 0
  · rw [compact_dipole_dual_radial_div]
    exact memLp_const 0
  · rw [compact_dipole_dual_angular_div]
    exact actual_compact_chart_continuous_support_memLp (compact_dipole_chart_contDiff β).continuous
      (compact_dipole_chart_support β)

theorem actual_compact_dipole_dual_current_subcritical {β : ℝ} (B : |β|≤1)
    (t : ℝ) (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    t^2*((compactDipoleDualRadialCurrent t φ)^2/radialWeight t+
      (compactDipoleDualAngularCurrent β t φ)^2/angularWeight t)≤1 := by
  have U:|compactDipoleDualAngularCurrent β t φ|≤1:=(compact_dipole_dual_angular_current_abs_bound β t φ).trans B
  have V:(compactDipoleDualAngularCurrent β t φ)^2≤1:=by
    have N:=pow_le_pow_left₀ (abs_nonneg _) U 2
    rw [sq_abs,one_pow] at N
    exact N
  have D:t^2≤1:=by nlinarith only [mul_nonneg T.1.le (sub_nonneg.mpr T.2.le)]
  unfold compactDipoleDualRadialCurrent
  simp only [zero_pow (by norm_num : (2:ℕ)≠0),zero_div,zero_add]
  have L:(compactDipoleDualAngularCurrent β t φ)^2/angularWeight t≤1:=
    (div_le_self (sq_nonneg _) (actual_angular_weight_at_least_one T)).trans V
  exact (mul_le_mul_of_nonneg_left L (sq_nonneg _)).trans (by simpa only [mul_one] using D)

#print axioms actual_compact_dipole_dual_current_data
#print axioms actual_compact_dipole_dual_current_subcritical
end AdS4CFT3.DiskQES.Angular
