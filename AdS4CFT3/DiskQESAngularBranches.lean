import Mathlib.Analysis.Calculus.Deriv.MeanValue
import AdS4CFT3.RenyiDiskJacobiCore
import AdS4CFT3.DiskQESArea

/-!
# Anchored / axis-regular angular Jacobi branches for the AdS₄ quantum extremal disk

A non-radial entropy gradient excites angular modes of the hemisphere.
The boundary-shape mode Uₙ is nonzero at the conformal rim and cannot
by itself be the anchored response. The companion combination below
is normalized by a physical radial flux Wronskian. It produces the
correct jump of the inverse of (p h′)′−n² w h for every n>1.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def wr (n : ℝ) := 2*n*(n^2-1)
def anchorMode (n t : ℝ) := (U n t-U (-n) t)/wr n
def anchorFlux (n t : ℝ) := (J n t-J (-n) t)/wr n
def modeSlope (n t : ℝ) := (vel n t-vel (-n) t)/wr n

theorem weights_agree (t : ℝ) : radialWeight t=p t ∧ angularWeight t=w t := ⟨rfl,rfl⟩

theorem wr_pos {n : ℝ} (hn : 1<n) : 0<wr n := by
  have h : 0<n^2-1 := by nlinarith only [mul_pos (sub_pos.mpr hn) (by linarith only [hn] : 0<n+1)]
  unfold wr; exact mul_pos (by linarith only [hn]) h

theorem reciprocal_power (n : ℝ) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : B (-n) t=(B n t)⁻¹ := by
  unfold B; rw [neg_div,rpow_neg (pos h.1.le h.2).le]

theorem complementary_wronskian (n : ℝ) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) :
    U (-n) t*J n t-U n t*J (-n) t=wr n := by
  have b : 0<B n t := rpow_pos_of_pos (pos h.1.le h.2) _
  unfold U J wr; rw [reciprocal_power n h]; field_simp [h.1.ne',b.ne'] <;> ring

theorem flux_normalized {n t : ℝ} (hn : 1<n) (h : t∈Ioo (0:ℝ) 1) :
    U n t*anchorFlux n t-anchorMode n t*J n t=1 := by
  have E:=complementary_wronskian n h
  unfold anchorFlux anchorMode; field_simp [(wr_pos hn).ne']; linarith only [E]

theorem anchor_deriv (n : ℝ) {t : ℝ} (h0 : 0≤t) (h1 : t<1) :
    HasDerivAt (anchorMode n) (modeSlope n t) t :=
  ((UD n h0 h1).fun_sub (UD (-n) h0 h1)).div_const (wr n)

theorem anchor_current (n : ℝ) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) :
    p t*modeSlope n t=anchorFlux n t := by
  have A:=current n h.1 h.2; rw [(UD n h.1.le h.2).deriv] at A
  have B:=current (-n) h.1 h.2; rw [(UD (-n) h.1.le h.2).deriv] at B
  unfold modeSlope anchorFlux
  rw [mul_div_assoc',mul_sub,A,B]

theorem anchor_equation (n : ℝ) {t : ℝ} (h : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (anchorFlux n) (n^2*w t*anchorMode n t) t := by
  apply (((JD n h.1 h.2).fun_sub (JD (-n) h.1 h.2)).div_const (wr n)).congr_deriv
  unfold anchorMode; ring

theorem regulated_anchors {n : ℝ} (hn : 1<n) :
    anchorMode n 0=0 ∧ U n 1=0 ∧ ContinuousAt (anchorMode n) 0 ∧ ContinuousAt (U n) 1 := by
  have e:=center (lt_trans zero_lt_one hn)
  exact ⟨by simp [anchorMode,U_zero],e.2.1,(anchor_deriv n le_rfl zero_lt_one).continuousAt,e.1⟩

theorem axis_mode_positive {n t : ℝ} (hn : 1<n) (h : t∈Ico (0:ℝ) 1) : 0<U n t := by
  unfold U; apply mul_pos (rpow_pos_of_pos (pos h.1 h.2) _)
  have := mul_nonneg (lt_trans zero_lt_one hn).le h.1; linarith

def quotientMode (n t : ℝ) := anchorMode n t/U n t

theorem quotient_derivative {n t : ℝ} (hn : 1<n) (h : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (quotientMode n) (1/(p t*(U n t)^2)) t := by
  have b:=(axis_mode_positive hn ⟨h.1.le,h.2⟩).ne'
  have a : 0<p t := div_pos (gap h.1.le h.2) (sq_pos_of_pos h.1)
  have A:=anchor_current n h
  have B:=current n h.1 h.2; rw [(UD n h.1.le h.2).deriv] at B
  have W:=flux_normalized hn h; rw [←A,←B] at W
  apply ((anchor_deriv n h.1.le h.2).fun_div (UD n h.1.le h.2) b).congr_deriv
  field_simp [b,a.ne']; linarith only [W]

theorem anchored_positive {n t : ℝ} (hn : 1<n) (h : t∈Ioo (0:ℝ) 1) : 0<anchorMode n t := by
  have M : StrictMonoOn (quotientMode n) (Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    · intro x hx; exact ((anchor_deriv n hx.1 hx.2).continuousAt.div (UD n hx.1 hx.2).continuousAt
        (axis_mode_positive hn hx).ne').continuousWithinAt
    · intro x hx; rw [interior_Ico] at hx
      rw [(quotient_derivative hn hx).deriv]
      exact div_pos zero_lt_one (mul_pos (div_pos (gap hx.1.le hx.2) (sq_pos_of_pos hx.1))
        (sq_pos_of_pos (axis_mode_positive hn ⟨hx.1.le,hx.2⟩)))
  have H:=M (show (0:ℝ)∈Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) ⟨h.1.le,h.2⟩ h.1
  rw [show quotientMode n 0=0 by simp [quotientMode,(regulated_anchors hn).1] ] at H
  exact (div_pos_iff_of_pos_right (axis_mode_positive hn ⟨h.1.le,h.2⟩)).mp H

#print axioms flux_normalized
#print axioms anchored_positive
end AdS4CFT3.DiskQES.Angular
