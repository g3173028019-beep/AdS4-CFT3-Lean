import AdS4CFT3.EinsteinCornerQuarticAngleCore
import AdS4CFT3.EinsteinCornerQuarticArea

/-! # An integrable majorant for the cubic correction to the CFT₃ opening angle. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

theorem angle_corr_bound {z s : ℝ} (Z : z∈Icc (0:ℝ) 1) (S : 1≤s) :
    |anglesCorr z s|≤9/s^2 := by
  have sp:=zero_lt_one.trans_le S; obtain ⟨p,P,E⟩:=p_bounds Z.1 sp
  have e : 0<anglesE z s := sp.trans_le E
  have zp : 0≤z := Z.1
  have s2 : s≤s^2 := by nlinarith only [mul_le_mul_of_nonneg_left S sp.le]
  have z2 : z^2≤1 := pow_le_one₀ Z.1 Z.2
  have X : 0≤anglesN z s := by unfold anglesN; positivity
  have N : anglesN z s≤11*s^2 := by
    unfold anglesN
    have prod:=mul_le_mul_of_nonneg_left Z.2 (show 0≤3*s+2 by positivity)
    nlinarith only [prod,s2,S,z2]
  have D : anglesN z s/(anglesE z s+s)≤(11/2)*s := by
    rw [div_le_iff₀ (add_pos e sp)]
    nlinarith only [N,mul_le_mul_of_nonneg_left E sp.le]
  have NN : s+2*z+anglesN z s/(anglesE z s+s)≤9*s := by linarith only [D,S,Z.2]
  have Q : s*s^2≤s*(anglesP z s+anglesE z s) :=
    mul_le_mul_of_nonneg_left (P.trans (le_add_of_nonneg_right e.le)) sp.le
  unfold anglesCorr
  rw [abs_div,abs_neg,abs_of_pos (show 0<s+2*z+anglesN z s/(anglesE z s+s) by positivity),
    abs_of_pos (mul_pos sp (add_pos p e))]
  calc _≤(9*s)/(s*s^2) := div_le_div₀ (by positivity) NN (mul_pos sp (sq_pos_of_pos sp)) Q
       _=_ := by field_simp [sp.ne']

def angleCorrection (u y : ℝ) := anglesCorr (u^2) (baseSq y)

theorem angle_correction_L1 {u : ℝ} (U : u∈Icc (0:ℝ) 1) : Integrable (angleCorrection u) := by
  have M : Measurable (angleCorrection u) := by unfold angleCorrection anglesCorr anglesN anglesE anglesP baseSq; fun_prop
  apply (cauchySecond_int.const_mul 9).mono' M.aestronglyMeasurable
  apply ae_of_all _; intro y; rw [Real.norm_eq_abs]
  have h:=angle_corr_bound ⟨sq_nonneg u,pow_le_one₀ U.1 U.2⟩ (base_at_least_one y)
  simpa only [angleCorrection,cauchySecond,mul_one_div] using h

#print axioms angle_corr_bound
end AdS4CFT3.EinsteinCorner
