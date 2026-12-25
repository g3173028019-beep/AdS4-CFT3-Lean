import AdS4CFT3.EinsteinCornerSmoothAngle
import AdS4CFT3.EinsteinCornerQuarticAreaCore

/-!
# Removing the second angular turning-point obstruction

With z=1/H² and s=1+y² the peak-subtracted angle density is
(s+1+2z)/(P+E), P=(s+z)(s+2z), E=√(P(1+z)).
The apparently singular (E−s)/z is rationalized exactly. This
representation makes the u³ opening correction genuinely integrable.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

def anglesP (z s : ℝ) := (s+z)*(s+2*z)
def anglesE (z s : ℝ) := sqrt (anglesP z s*(1+z))
def anglesN (z s : ℝ) := s^2+3*s+(3*s+2)*z+2*z^2
def anglesB (z s : ℝ) := (s+1+2*z)/(anglesP z s+anglesE z s)
def anglesCorr (z s : ℝ) :=
  -(s+2*z+anglesN z s/(anglesE z s+s))/(s*(anglesP z s+anglesE z s))

theorem p_bounds {z s : ℝ} (Z : 0≤z) (S : 0<s) :
    0<anglesP z s ∧ s^2≤anglesP z s ∧ s≤anglesE z s := by
  have p : 0<anglesP z s := by unfold anglesP; positivity
  have j : s^2≤anglesP z s := by unfold anglesP; nlinarith only [mul_nonneg S.le Z,sq_nonneg z]
  refine ⟨p,j,?_⟩
  apply (le_sqrt S.le (mul_nonneg p.le (by positivity))).mpr
  exact j.trans (le_mul_of_one_le_right p.le (by linarith only [Z]))

theorem e_subtracted {z s : ℝ} (Z : 0≤z) (S : 0<s) :
    anglesE z s-s=z*anglesN z s/(anglesE z s+s) := by
  obtain ⟨p,_,e⟩:=p_bounds Z S
  have n : 0<anglesE z s+s := add_pos (S.trans_le e) S
  have h : anglesE z s^2=anglesP z s*(1+z) := sq_sqrt (by positivity)
  rw [eq_div_iff n.ne']; unfold anglesN anglesP at *
  linear_combination (norm:=ring_nf) h

theorem exact_second_angle {z s : ℝ} (Z : 0≤z) (S : 0<s) :
    anglesB z s=1/s+z*anglesCorr z s := by
  obtain ⟨p,_,e⟩:=p_bounds Z S
  have n := add_pos (S.trans_le e) S
  have k := add_pos p (S.trans_le e)
  have h:=(eq_div_iff n.ne').mp (e_subtracted Z S)
  unfold anglesB anglesCorr
  field_simp [S.ne',n.ne',k.ne']
  unfold anglesP anglesN at *
  linear_combination (norm:=ring_nf) -h

theorem damp_scaled (u y : ℝ) :
    anglesP (u^2) (baseSq y)*damping u y=anglesE (u^2) (baseSq y) := by
  let z:=u^2; let s:=baseSq y
  have P:= (p_bounds (sq_nonneg u) (base_strict y)).1
  have D:=damping_square u y
  have e : 1+radialSq u y=s+z := by unfold radialSq s z baseSq; ring
  rw [e,show s+z+u^2=s+2*z by unfold z; ring] at D
  change damping u y^2=(1+z)/anglesP z s at D
  have W:=(eq_div_iff P.ne').mp D
  change damping u y^2*anglesP z s=1+z at W
  apply (sq_eq_sq₀ (mul_nonneg P.le (damping_pos _ _).le) (sqrt_nonneg _)).mp
  rw [mul_pow]; change anglesP z s^2*damping u y^2=sqrt (anglesP z s*(1+z))^2
  rw [sq_sqrt (by have k:=sq_nonneg u; change 0≤anglesP z s*(1+u^2); positivity)]
  linear_combination (norm:=ring_nf) anglesP z s*W

theorem angular_fit (u y : ℝ) : angleCore u y=anglesB (u^2) (baseSq y) := by
  have d:=damp_scaled u y; unfold angleCore anglesB; rw [←d]
  have e : 1+radialSq u y=baseSq y+u^2 := by unfold radialSq baseSq; ring
  have g : 2+radialSq u y+u^2=baseSq y+1+2*u^2 := by unfold radialSq baseSq; ring
  rw [e,g]; unfold anglesP; congr 1; ring

theorem angle_correction_origin {s : ℝ} (S : 0<s) : anglesCorr 0 s= -3/(2*s^2) := by
  have e : anglesE 0 s=s := by simp [anglesE,anglesP,←sq,sqrt_sq S.le]
  unfold anglesCorr; rw [e]; simp only [anglesP,anglesN,mul_zero,add_zero,zero_pow (by decide : (2:ℕ)≠0)]
  have a : 0<s+s := by positivity
  have k : 0<s*s+s := by positivity
  field_simp [S.ne',a.ne',k.ne'] <;> ring

#print axioms exact_second_angle
#print axioms angular_fit
end AdS4CFT3.EinsteinCorner
