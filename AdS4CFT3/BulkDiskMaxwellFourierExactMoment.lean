import AdS4CFT3.BulkDiskMaxwellFourierStress

/-!
# Closed all-wave-number pair response

There is no series truncation in the radial Maxwell boost integral.
Set α=2k. Five integrations by parts of (R²−z²)² cosh(α z)
give an elementary primitive; both ends are evaluated exactly.
The apparent α⁻⁵ singularity must be removed at k=0, not used as
evidence for a divergent zero-momentum response.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Fourier

def polynomial (R z : ℝ) := (R^2-z^2)^2
def P1 (R z : ℝ) := -4*(z*(R^2-z^2))
def P2 (R z : ℝ) := -4*R^2+12*z^2
def P3 (z : ℝ) := 24*z
def primitive (R α z : ℝ) := polynomial R z*sinh (α*z)/α-P1 R z*cosh (α*z)/α^2+
  P2 R z*sinh (α*z)/α^3-P3 z*cosh (α*z)/α^4+24*sinh (α*z)/α^5
def moment (R α : ℝ) := ∫z in (0:ℝ)..R,polynomial R z*cosh (α*z)
def normalized (u : ℝ) := ((u^2+3)*sinh u-3*u*cosh u)/u^5

theorem polynomial_jets (R z : ℝ) :
    HasDerivAt (polynomial R) (P1 R z) z ∧ HasDerivAt (P1 R) (P2 R z) z ∧
    HasDerivAt (P2 R) (P3 z) z ∧ HasDerivAt P3 24 z := by
  let I:=hasDerivAt_id' z; have K:=(I.fun_pow 2).const_sub (R^2)
  constructor
  · apply (K.fun_pow 2).congr_deriv; unfold P1; ring
  constructor
  · apply ((I.fun_mul K).const_mul (-4)).congr_deriv; unfold P2; ring
  constructor
  · apply (((I.fun_pow 2).const_mul 12).const_add (-4*R^2)).congr_deriv; unfold P3; ring
  · unfold P3; apply (I.const_mul 24).congr_deriv; ring

theorem primitive_d (R : ℝ) {α : ℝ} (A : α≠0) (z : ℝ) :
    HasDerivAt (primitive R α) (polynomial R z*cosh (α*z)) z := by
  obtain ⟨p,q,r,s⟩:=polynomial_jets R z
  have I:=(hasDerivAt_id' z).const_mul α
  have U:=I.sinh; have V:=I.cosh
  have d0:=(p.fun_mul U).div_const α
  have d1:=(q.fun_mul V).div_const (α^2)
  have d2:=(r.fun_mul U).div_const (α^3)
  have d3:=(s.fun_mul V).div_const (α^4)
  have d4:=(U.const_mul 24).div_const (α^5)
  apply ((((d0.fun_sub d1).fun_add d2).fun_sub d3).fun_add d4).congr_deriv
  field_simp [A] <;> ring

theorem eval_moment (R : ℝ) {α : ℝ} (A : α≠0) :
    moment R α=8*((α^2*R^2+3)*sinh (α*R)-3*α*R*cosh (α*R))/α^5 := by
  have C : Continuous (fun z:ℝ=>polynomial R z*cosh (α*z)) := by unfold polynomial; fun_prop
  unfold moment
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>primitive_d R A z) (C.intervalIntegrable _ _)]
  unfold primitive polynomial P1 P2 P3; simp
  field_simp [A] <;> ring

theorem normalized_value {R g2 L : ℝ} (LP : 0<L) (g : 0<g2) (rp : 0<R) (a θ x y : ℝ)
    {k : ℝ} (K : k≠0) :
    pairEnergy L g2 R a k θ x y=2*π^2*a^2*R^4/g2*normalized (2*k*R) := by
  rw [pair_integral LP g rp]; change _*moment R (2*k)=_
  rw [eval_moment R (mul_ne_zero (by norm_num) K)]
  unfold normalized; field_simp [g.ne',rp.ne',K]; ring

theorem zero_value {R : ℝ} (rp : 0<R) : moment R 0=8*R^5/15 := by
  simpa [moment,polynomial] using flat_ball_moment rp

theorem strict_finite_wave {R : ℝ} (rp : 0<R) {k : ℝ} (K : k≠0) : moment R 0<moment R (2*k) := by
  unfold moment
  have C : Continuous (polynomial R) := by unfold polynomial; fun_prop
  have D : Continuous (fun z=>polynomial R z*cosh (2*k*z)) := by unfold polynomial; fun_prop
  have P : ∀z∈Ioo (0:ℝ) R,polynomial R z*cosh (0*z)<polynomial R z*cosh (2*k*z) := by
    intro z Z; have p : 0<polynomial R z := by unfold polynomial; apply sq_pos_of_ne_zero; nlinarith only [mul_pos (sub_pos.mpr Z.2) (show 0<R+z by linarith only [rp,Z.1])]
    simp only [zero_mul,cosh_zero,mul_one]; apply lt_mul_of_one_lt_right p
    exact (Real.one_lt_cosh.mpr (mul_ne_zero (mul_ne_zero (by norm_num) K) Z.1.ne'))
  have C0 : Continuous (fun z:ℝ=>polynomial R z*cosh (0*z)) := by simpa using C
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt rp C0.continuousOn D.continuousOn
  · intro z Z; simp only [zero_mul,cosh_zero,mul_one]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_cosh _)
  · have M : R/2∈Ioo (0:ℝ) R := ⟨by positivity,by linarith⟩
    exact ⟨R/2,Ioo_subset_Icc_self M,P _ M⟩

#print axioms eval_moment
#print axioms normalized_value
#print axioms strict_finite_wave
end AdS4CFT3.BulkDiskModular.Maxwell.Fourier
