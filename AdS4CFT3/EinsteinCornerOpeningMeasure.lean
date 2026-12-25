import AdS4CFT3.EinsteinCornerSmoothArea

/-!
# The boundary opening angle and the finite Einstein smooth-corner charge

At u=1/H→0 the half-opening has a narrow Cauchy peak at y=0.
Pointwise substitution inside its integral misses π/2 entirely.
Subtracting that peak exactly gives a uniformly integrable remainder;
the normalized deficit tends to π, which converts the finite-height
area coefficient into σ=L²/(8πG) in the physical opening angle.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

def radialSq (u y : ℝ) := u^2+y^2
def damping (u y : ℝ) := densityU u y*sqrt (1+u^2)/(1+radialSq u y)
def angleCore (u y : ℝ) := (2+radialSq u y+u^2)/
  ((1+radialSq u y)*(1+radialSq u y+u^2)*(1+damping u y))
def peak (u y : ℝ) := u/radialSq u y
def opening (u : ℝ) := 2*∫y in Ioi (0:ℝ),peak u y*damping u y

theorem radialSq_nonneg (u y : ℝ) : 0≤radialSq u y := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem damping_pos (u y : ℝ) : 0<damping u y := by
  unfold damping; have P:=densityU_pos u y; have Q:=radialSq_nonneg u y; positivity
theorem damping_square (u y : ℝ) :
    damping u y^2=(1+u^2)/((1+radialSq u y)*(1+radialSq u y+u^2)) := by
  have C : 0<1+radialSq u y := by linarith only [radialSq_nonneg u y]
  have D : 0<1+radialSq u y+u^2 := by positivity
  have E : densityU u y^2=(1+radialSq u y)/(1+radialSq u y+u^2) := by
    unfold densityU; rw [sq_sqrt (by positivity)]; unfold radialSq; ring
  unfold damping; rw [div_pow,mul_pow,E,sq_sqrt (by positivity)]
  field_simp [C.ne',D.ne'] <;> ring

theorem rational_angle (u y : ℝ) : 1-damping u y=radialSq u y*angleCore u y := by
  have s:=radialSq_nonneg u y; have f:=damping_pos u y
  have A : 0<1+radialSq u y := by positivity
  have B : 0<1+radialSq u y+u^2 := by positivity
  have C : 0<1+damping u y := by positivity
  have W:=(eq_div_iff (mul_pos A B).ne').mp (damping_square u y)
  unfold angleCore; rw [mul_div_assoc',eq_div_iff (mul_pos (mul_pos A B) C).ne']
  linear_combination (norm:=ring_nf) -W

theorem angleCore_range (u y : ℝ) : 0<angleCore u y ∧ angleCore u y≤2*(1+y^2)⁻¹ := by
  have s:=radialSq_nonneg u y; have f:=damping_pos u y
  have A : 0<1+radialSq u y := by positivity
  have B : 0<1+radialSq u y+u^2 := by positivity
  have C : 0<1+damping u y := by positivity
  have D : 0<1+y^2 := by positivity
  refine ⟨div_pos (by positivity) (mul_pos (mul_pos A B) C),?_⟩
  calc angleCore u y≤2/(1+radialSq u y) := by
         unfold angleCore; rw [div_le_div_iff₀ (mul_pos (mul_pos A B) C) A]
         nlinarith only [mul_nonneg A.le s,mul_nonneg A.le (sq_nonneg u),mul_nonneg (mul_pos A B).le f.le]
       _≤_ := by
         rw [←div_eq_mul_inv]; apply div_le_div_of_nonneg_left (by norm_num) D
         unfold radialSq; linarith only [sq_nonneg u]

theorem peak_form {u : ℝ} (P : 0<u) (y : ℝ) :
    peak u y=u⁻¹*(1+(u⁻¹*y)^2)⁻¹ := by
  unfold peak radialSq; have A : u^2+y^2≠0 := by positivity
  have B : (1+(u⁻¹*y)^2)≠0 := by positivity
  field_simp [P.ne',A,B] <;> ring

theorem reciprocal_turning {H : ℝ} (P : 0<H) :
    turning H=H⁻¹*sqrt (1+H⁻¹^2) := by
  apply (sq_eq_sq₀ (show 0≤turning H by unfold turning; positivity) (by positivity)).mp
  unfold turning; rw [div_pow,sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  field_simp [P.ne'] <;> ring

/-- Relate the Poisson peak and its damping to the genuine angular
increment of the descending wedge profile, not a fitted angle map. -/
theorem traded_angle {H h y v : ℝ} (A : 0<H) (P : 0<h) (V : v<0) (Y : 0≤y)
    (heightLaw : h^2*(1+(H*y)^2)=H^2) (Q : charge h v=turning H) :
    y*h^3/(-v)=peak H⁻¹ y*damping H⁻¹ y := by
  have L : 0<lag h v := div_pos (speed_pos _ _) (sq_pos_of_pos P)
  have M : (1+h^2)≠0 := by positivity
  have C : 1/lag h v=turning H*h^4/(1+h^2) := by
    rw [←Q]; unfold lag charge; field_simp [P.ne',(speed_pos h v).ne',M] <;> ring
  have S : radialSq H⁻¹ y=1/h^2 := by
    unfold radialSq; rw [eq_div_iff (pow_ne_zero 2 P.ne')]
    field_simp [A.ne']; linear_combination (norm:=ring_nf) heightLaw
  have W : y*h^3/(-v)=angularArea H y*(1/lag h v) := by
    rw [←traded_area A P V Y heightLaw Q]; field_simp [L.ne']
  rw [W,C,reciprocal_turning A,same_density A]; unfold peak damping; rw [S]
  have D : 1+1/h^2≠0 := by positivity
  field_simp [P.ne',M,D] <;> ring

#print axioms traded_angle
end AdS4CFT3.EinsteinCorner
