import AdS4CFT3.DiskQESArea

/-!
# The exceptional dipole Jacobi Green function of the quantum extremal disk

The Wronskian of the naive ±n basis vanishes at n=1. The second
solution is obtained by genuine reduction of order, yielding a
logarithmic factor even though the regular branch is elementary.
The boundary translation mode is not the anchored response; these
two solutions have unit radial-flux Wronskian.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Dipole
open AnnularRT

def axisMode (t : ℝ) := sqrt (1-t^2)
def axisSlope (t : ℝ) := -t/axisMode t
def axisFlux (t : ℝ) := -axisMode t/t
def seed (t : ℝ) := t/(2*(1-t^2))-(log (1+t)-log (1-t))/4
def seedSlope (t : ℝ) := t^2/(1-t^2)^2
def rimMode (t : ℝ) := axisMode t*seed t
def rimSlope (t : ℝ) := axisSlope t*seed t+axisMode t*seedSlope t
def rimFlux (t : ℝ) := axisFlux t*seed t+(axisMode t)⁻¹

theorem gap_positive {t : ℝ} (h : t∈Ico (0:ℝ) 1) : 0<1-t^2 := by
  nlinarith only [mul_pos (sub_pos.mpr h.2) (by linarith only [h.1] : 0<1+t)]

theorem axis_positive {t : ℝ} (h : t∈Ico (0:ℝ) 1) : 0<axisMode t := sqrt_pos.mpr (gap_positive h)
theorem axis_square {t : ℝ} (h : t∈Ico (0:ℝ) 1) : (axisMode t)^2=1-t^2 := sq_sqrt (gap_positive h).le

theorem axis_deriv {t : ℝ} (h : t∈Ico (0:ℝ) 1) : HasDerivAt axisMode (axisSlope t) t := by
  apply ((((hasDerivAt_id' t).fun_pow 2).const_sub 1).sqrt (gap_positive h).ne').congr_deriv
  unfold axisSlope axisMode; ring

theorem seed_derivative {t : ℝ} (h : t∈Ico (0:ℝ) 1) : HasDerivAt seed (seedSlope t) t := by
  have D:=hasDerivAt_id' t
  have P : 1+t≠0 := by linarith only [h.1]
  have M : 1-t≠0 := (sub_pos.mpr h.2).ne'
  have g:=(gap_positive h).ne'
  have r:=D.fun_div ((((D.fun_pow 2).const_sub 1)).const_mul 2) (mul_ne_zero (by norm_num : (2:ℝ)≠0) g)
  have l:=(((D.const_add 1).log P).fun_sub ((D.const_sub 1).log M)).div_const 4
  apply (r.fun_sub l).congr_deriv
  unfold seedSlope; field_simp [g,P,M]; ring

theorem rim_deriv {t : ℝ} (h : t∈Ico (0:ℝ) 1) : HasDerivAt rimMode (rimSlope t) t := by
  apply ((axis_deriv h).fun_mul (seed_derivative h)).congr_deriv
  unfold rimSlope; ring

theorem axis_current {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : radialWeight t*axisSlope t=axisFlux t := by
  let I : t∈Ico (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  unfold radialWeight ang axisSlope axisFlux; rw [←axis_square I]
  field_simp [(axis_positive I).ne',h.1.ne'] <;> ring

theorem order_reduction {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : radialWeight t*(axisMode t)^2*seedSlope t=1 := by
  let I : t∈Ico (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  unfold seedSlope radialWeight ang; rw [axis_square I]
  field_simp [(gap_positive I).ne',h.1.ne']

theorem rim_current {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : radialWeight t*rimSlope t=rimFlux t := by
  have V:=(axis_positive ⟨h.1.le,h.2⟩).ne'; have I:=order_reduction h
  unfold rimSlope rimFlux; rw [←axis_current h]
  field_simp [V]; linear_combination I

theorem axis_equation {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : HasDerivAt axisFlux (angularWeight t*axisMode t) t := by
  let I : t∈Ico (0:ℝ) 1 := ⟨h.1.le,h.2⟩; have V:=(axis_positive I).ne'
  apply ((axis_deriv I).neg.fun_div (hasDerivAt_id' t) h.1.ne').congr_deriv
  unfold axisSlope angularWeight ang; rw [←axis_square I]; field_simp [V,h.1.ne']
  simp only [Pi.neg_apply]
  nlinarith only [axis_square I]

theorem rim_equation {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : HasDerivAt rimFlux (angularWeight t*rimMode t) t := by
  let I : t∈Ico (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  have V:=(axis_positive I).ne'
  apply (((axis_equation h).fun_mul (seed_derivative I)).fun_add ((axis_deriv I).inv V)).congr_deriv
  unfold rimMode axisFlux axisSlope seedSlope
  rw [←axis_square I]; field_simp [V,h.1.ne'] <;> ring

theorem normalized_W {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : axisMode t*rimFlux t-rimMode t*axisFlux t=1 := by
  unfold rimFlux rimMode; field_simp [(axis_positive ⟨h.1.le,h.2⟩).ne']; ring

def green (s t : ℝ) := -rimMode (min s t)*axisMode (max s t)

theorem diagonal {s : ℝ} (h : s∈Ioo (0:ℝ) 1) : green s s= -s/2+(1-s^2)*(log (1+s)-log (1-s))/4 := by
  simp only [green,min_self,max_self,rimMode]
  rw [show - (axisMode s*seed s)*axisMode s= -(axisMode s)^2*seed s by ring,axis_square ⟨h.1.le,h.2⟩]
  unfold seed; field_simp [(gap_positive ⟨h.1.le,h.2⟩).ne'] <;> ring

theorem dipole_half_depth : green (1/2) (1/2)= -1/4+3*log 3/16 := by
  rw [diagonal (by constructor <;> norm_num),←log_div (by norm_num) (by norm_num)]
  norm_num; ring

#print axioms rim_equation
#print axioms normalized_W
#print axioms dipole_half_depth
end AdS4CFT3.DiskQES.Dipole
