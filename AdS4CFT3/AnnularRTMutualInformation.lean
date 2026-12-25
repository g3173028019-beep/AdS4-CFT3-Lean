import AdS4CFT3.AnnularRTActionKink
import AdS4CFT3.AnnularRTModulusDictionary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-disk CFT₃ mutual information and the physical separation transition

The disconnected and optimized areas carry identical perimeter terms.
Using the classical RT entropy A/(4G₄), the mutual information has a
fixed normalization, not just a phase label. Its threshold is given
for arbitrary radii by the conformal inversive separation; at equal
radii this reduces to d*=2R cosh W*. The statement concerns leading
classical RT; finite-G bulk entanglement is not set to zero.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def rtScale (L G : ℝ) := π*L^2/G
def diskMutual (L G w : ℝ) := rtScale L G*(-1-optimizedHalf w)
def criticalDistance (r R : ℝ) := sqrt (r^2+R^2+2*r*R*cosh (2*criticalModulus))

theorem rt_scale_positive {L G : ℝ} (lp : 0<L) (gp : 0<G) : 0<rtScale L G :=
  div_pos (mul_pos pi_pos (sq_pos_of_pos lp)) gp

theorem perimeter_cancellation_dictionary (L G perimeter w : ℝ) :
    (perimeter+(2*π*L^2)*(-2))/(4*G)-(perimeter+(2*π*L^2)*(2*optimizedHalf w))/(4*G)=diskMutual L G w := by
  unfold diskMutual rtScale; ring

theorem disk_mutual_nonneg {L G : ℝ} (lp : 0<L) (gp : 0<G) (w : ℝ) : 0≤diskMutual L G w :=
  mul_nonneg (rt_scale_positive lp gp).le (sub_nonneg.mpr (optimized_le_caps w))

theorem disk_mutual_positive_iff {L G w : ℝ} (lp : 0<L) (gp : 0<G) (wp : 0<w) :
    0<diskMutual L G w ↔ w<criticalModulus := by
  by_cases h : w<criticalModulus
  · have area := (select_spec ⟨wp,h⟩).2
    have E : optimizedHalf w< -1 := by rw [optimized_below ⟨wp,h⟩]; unfold connectedArea at area; linarith
    exact iff_of_true (mul_pos (rt_scale_positive lp gp) (sub_pos.mpr E)) h
  · unfold diskMutual; rw [optimized_above (le_of_not_gt h),sub_self,mul_zero]; simp [h]

theorem disk_mutual_zero_iff {L G w : ℝ} (lp : 0<L) (gp : 0<G) (wp : 0<w) :
    diskMutual L G w=0 ↔ criticalModulus≤w := by
  have z := disk_mutual_nonneg lp gp w
  constructor
  · intro h; by_contra! k; have e := (disk_mutual_positive_iff lp gp wp).mpr k; linarith
  · intro h; unfold diskMutual; rw [optimized_above h,sub_self,mul_zero]

theorem disk_mutual_antitone {L G : ℝ} (lp : 0<L) (gp : 0<G) : AntitoneOn (diskMutual L G) (Ioi (0:ℝ)) := by
  intro x X y Y h; unfold diskMutual
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (optimizer_monotone X Y h) _) (rt_scale_positive lp gp).le

theorem disk_mutual_has_kink {L G : ℝ} (lp : 0<L) (gp : 0<G) : ¬DifferentiableAt ℝ (diskMutual L G) criticalModulus := by
  intro H; apply optimized_action_has_kink
  have F := (H.div_const (rtScale L G)).const_sub (-1)
  apply F.congr_of_eventuallyEq
  filter_upwards with x
  change optimizedHalf x= -1-diskMutual L G x/rtScale L G
  unfold diskMutual; field_simp [(rt_scale_positive lp gp).ne'] <;> ring

theorem critical_separation_criterion {r R d u v w : ℝ} (rp : 0<r) (Rp : 0<R)
    (C : Coaxial r R d u v) (fit : exp (2*w)=modulusRatio r R d u) (wp : 0<w) :
    d<criticalDistance r R ↔ w<criticalModulus := by
  have dp := (C.lo.trans C.ordered).trans C.hi
  have c := (show (0:ℝ)<π/18 by positivity).trans winning_interval.1
  have D := physical_separation_law rp Rp C fit
  unfold criticalDistance; rw [lt_sqrt dp.le,D,add_lt_add_iff_left]
  rw [mul_lt_mul_iff_right₀ (mul_pos (mul_pos (by norm_num) rp) Rp)]
  rw [cosh_lt_cosh,abs_of_pos (by linarith only [wp]),abs_of_pos (by linarith only [c])]
  constructor <;> intro h <;> linarith

theorem equal_radii_critical_distance {r : ℝ} (rp : 0<r) : criticalDistance r r=2*r*cosh criticalModulus := by
  have e : r^2+r^2+2*r*r*cosh (2*criticalModulus)=(2*r*cosh criticalModulus)^2 := by
    rw [cosh_two_mul]; linear_combination (norm:=ring_nf) -(2*r^2)*(cosh_sq_sub_sinh_sq criticalModulus)
  rw [criticalDistance,e,sqrt_sq (by positivity)]

#print axioms disk_mutual_has_kink
#print axioms critical_separation_criterion
end AdS4CFT3.AnnularRT
