import AdS4CFT3.AnnularRTMomentum
import AdS4CFT3.AnnularRTWaistChart

/-!
# The regular waist chart solves the conserved Euler equation

For a given waist a, q=√(1−a²)/a². Substitution t=a sin s
factorizes the turning margin as cos²s[1+(1−a²)sin²s].
Thus the single smooth curve satisfies the correct positive and negative
scale-momentum equations on its two branches. At the turn its angular
parameter velocity is nonzero in log radius and zero in polar sine.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def waistCharge (a : ℝ) := sqrt (ang a)/a^2
def tVelocity (a s : ℝ) := a*cos s

theorem waistCharge_pos {a : ℝ} (A : a∈Ioo (0:ℝ) 1) : 0<waistCharge a :=
  div_pos (sqrt_pos.mpr (ang_pos A)) (sq_pos_of_pos A.1)

theorem charge_square {a : ℝ} (A : a∈Ioo (0:ℝ) 1) : (waistCharge a)^2=ang a/a^4 := by
  unfold waistCharge; rw [div_pow,sq_sqrt (ang_pos A).le]; ring

theorem turn_margin_factor {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (s : ℝ) :
    margin (zeta a s) (waistCharge a)=cos s^2*gapB a s := by
  unfold margin; rw [charge_square A]
  unfold zeta gapB ang
  have cs := sin_sq_add_cos_sq s
  field_simp [A.1.ne']
  linear_combination (norm:=ring_nf) -(1+(1-a^2)*sin s^2)*cs

theorem waist_turn_zero {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    margin a (waistCharge a)=0 := by simpa [zeta] using turn_margin_factor A (π/2)

theorem zeta_interior {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (I : s∈Ioo (0:ℝ) π) : zeta a s∈Ioo (0:ℝ) 1 := by
  refine ⟨mul_pos A.1 (sin_pos_of_pos_of_lt_pi I.1 I.2),?_⟩
  exact (mul_le_of_le_one_right A.1.le (sin_le_one s)).trans_lt A.2

theorem gapA_chart (a s : ℝ) : ang (zeta a s)=gapA a s := by unfold ang zeta gapA; ring

theorem slope_regularization {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (C : cos s≠0) :
    |tVelocity a s| *branchSlope (zeta a s) (waistCharge a)=waistSpeed a s := by
  have B := zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s)
  have G := (ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s)
  unfold tVelocity branchSlope
  rw [turn_margin_factor A,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,abs_mul,abs_of_pos A.1,gapA_chart]
  unfold waistSpeed waistCharge zeta
  field_simp [A.1.ne',abs_ne_zero.mpr C,(sqrt_pos.mpr B).ne',(sqrt_pos.mpr G).ne']

theorem tVelocity_is_derivative (a s : ℝ) : HasDerivAt (zeta a) (tVelocity a s) s := (hasDerivAt_sin s).const_mul a

theorem positive_branch_momentum {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (I : s∈Ioo (0:ℝ) (π/2)) :
    flux (zeta a s) (waistSpeed a s/tVelocity a s)=waistCharge a := by
  have cp := cos_pos_of_mem_Ioo ⟨by linarith only [I.1,pi_pos],I.2⟩
  have vp : 0<tVelocity a s := mul_pos A.1 cp
  have E := slope_regularization A cp.ne'; rw [abs_of_pos vp] at E
  have p : waistSpeed a s/tVelocity a s=branchSlope (zeta a s) (waistCharge a) := by rw [←E]; field_simp [vp.ne']
  rw [p]
  apply branch_flux (zeta_interior A ⟨I.1,I.2.trans (by linarith only [pi_pos])⟩)
  rw [turn_margin_factor A]; exact mul_pos (sq_pos_of_pos cp) (zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s))

theorem negative_branch_momentum {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (I : s∈Ioo (π/2) π) :
    flux (zeta a s) (waistSpeed a s/tVelocity a s)= -(waistCharge a) := by
  have J : π-s∈Ioo (0:ℝ) (π/2) := ⟨sub_pos.mpr I.2,by linarith only [I.1]⟩
  have L := positive_branch_momentum A J
  rw [waistSpeed_reflection] at L
  simp only [zeta,tVelocity,sin_pi_sub,cos_pi_sub,mul_neg,div_neg] at L
  have odd (t p : ℝ) : flux t (-p)= -flux t p := by simp [flux,radicand,neg_div]
  rw [odd] at L
  exact neg_eq_iff_eq_neg.mp L

#print axioms positive_branch_momentum
#print axioms negative_branch_momentum
end AdS4CFT3.AnnularRT
