import AdS4CFT3.BulkScalarPacketFractionalMeasure

/-!
# Regularizing the alternate-quantization virial weight without altering the field

The positive smoothing (z²+ε²)^(s/2) has a particularly useful
Euler derivative: z*d/dz is s z²/(z²+ε²) times the weight. This,
rather than the generally nonintegrable unweighted derivative, is
what the zero-flux shape current samples. Both quantities have an
integrable ε-independent majorant on the unit half-ball for s>−1.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

def soft (s ε z : ℝ) := (z^2+ε^2)^(s/2)
def frac (ε z : ℝ) := z^2/(z^2+ε^2)
def softEuler (s ε z : ℝ) := s*frac ε z*soft s ε z

theorem soft_pos (s : ℝ) {ε : ℝ} (ep : 0<ε) (z : ℝ) : 0<soft s ε z :=
  rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos ep)) _

theorem soft_smooth (s : ℝ) {ε : ℝ} (ep : 0<ε) : ContDiff ℝ 1 (soft s ε) := by
  have C : ContDiff ℝ 1 (fun z:ℝ=>z^2+ε^2) := (contDiff_id.pow 2).add contDiff_const
  exact C.rpow_const_of_ne (fun z=>(add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos ep)).ne')

theorem soft_jet (s : ℝ) {ε : ℝ} (ep : 0<ε) (z : ℝ) :
    HasDerivAt (soft s ε) (s*z*soft s ε z/(z^2+ε^2)) z := by
  have base:=add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos ep)
  have J:=(((hasDerivAt_id' z).fun_pow 2).add_const (ε^2)).rpow_const (p:=s/2) (Or.inl base.ne')
  apply J.congr_deriv
  unfold soft; rw [rpow_sub_one base.ne']; field_simp [base.ne'] <;> ring

theorem frac_between {ε : ℝ} (ep : 0<ε) (z : ℝ) : 0≤frac ε z ∧ frac ε z≤1 := by
  have h:=add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos ep)
  exact ⟨div_nonneg (sq_nonneg _) h.le,(div_le_one h).mpr (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem unsoftened (s : ℝ) {z : ℝ} (zp : 0<z) : soft s 0 z=z^s := by
  unfold soft; rw [zero_pow two_ne_zero,add_zero,←rpow_two,←rpow_mul zp.le]
  congr 1; ring

theorem soft_limit (s : ℝ) {z : ℝ} (zp : 0<z) :
    Tendsto (fun ε=>soft s ε z) (𝓝[>] 0) (𝓝 (z^s)) := by
  have J : ContinuousAt (fun ε:ℝ=>z^2+ε^2) 0 := continuousAt_const.add (continuousAt_id.pow 2)
  have p0 : z^2+(0:ℝ)^2≠0 := by positivity
  have C : ContinuousAt (fun ε=>soft s ε z) 0 := J.rpow_const (Or.inl p0)
  rw [←unsoftened s zp]; exact C.continuousWithinAt.tendsto

theorem euler_limit (s : ℝ) {z : ℝ} (zp : 0<z) :
    Tendsto (fun ε=>softEuler s ε z) (𝓝[>] 0) (𝓝 (s*z^s)) := by
  have p0 : z^2+(0:ℝ)^2≠0 := by positivity
  have C : ContinuousAt (fun ε=>frac ε z) 0 := continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2)) p0
  have F : frac 0 z=1 := by simp [frac,zp.ne']
  have J:=((C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))).const_mul s).mul (soft_limit s zp)
  rwa [F,mul_one] at J

theorem soft_majorant {s ε z : ℝ} (s1 : s≤1) (ep : 0<ε) (e1 : ε≤1) (zp : 0<z) (z1 : z≤1) :
    soft s ε z≤2+z^s := by
  by_cases h : 0≤s
  · have base : z^2+ε^2≤2 := by nlinarith only [sq_le_sq₀ zp.le zero_le_one |>.2 z1,sq_le_sq₀ ep.le zero_le_one |>.2 e1]
    have a:=rpow_le_rpow (add_nonneg (sq_nonneg z) (sq_nonneg ε)) base (by linarith : 0≤s/2)
    have b:=rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) (by linarith only [s1] : s/2≤1)
    rw [rpow_one] at b
    exact a.trans (b.trans (le_add_of_nonneg_right (rpow_nonneg zp.le _)))
  · have B:=rpow_le_rpow_of_nonpos (sq_pos_of_pos zp) (le_add_of_nonneg_right (sq_nonneg ε)) (by linarith : s/2≤0)
    have eq : (z^2)^(s/2)=z^s := by simpa only [soft,zero_pow two_ne_zero,add_zero] using unsoftened s zp
    rw [eq] at B; exact B.trans (le_add_of_nonneg_left (by norm_num))

theorem euler_majorant {s ε z : ℝ} (s1 : s≤1) (ep : 0<ε) (e1 : ε≤1) (zp : 0<z) (z1 : z≤1) :
    |softEuler s ε z|≤|s| *(2+z^s) := by
  obtain ⟨lo,hi⟩:=frac_between ep z
  unfold softEuler; rw [abs_mul,abs_mul,abs_of_nonneg lo,abs_of_pos (soft_pos s ep z),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (mul_le_of_le_one_left (soft_pos s ep z).le hi).trans (soft_majorant s1 ep e1 zp z1)

#print axioms soft_jet
#print axioms euler_majorant
end AdS4CFT3.ScalarPacket.Shape
