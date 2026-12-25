import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Concentric circular boundaries in static vacuum AdS₄

For a surface of revolution in Poincaré coordinates, use the radial
scale u=log √(ρ²+z²) and polar sine t=z/√(ρ²+z²). In these variables
the reduced area per 2πL² is √(1+(1−t²)u'²)/t². The scale is a
cyclic coordinate: no ansatz about a catenoid or its critical spacing
has been made. This treats connected surfaces with *two* boundaries,
as opposed to superposing the RT surfaces of separate disks.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def ang (t : ℝ) := 1-t^2
def rho (t u : ℝ) := exp u*sqrt (ang t)
def depth (t u : ℝ) := exp u*t
def radialVelocity (t u p : ℝ) := exp u*(ang t*p-t)/sqrt (ang t)
def depthVelocity (t u p : ℝ) := exp u*(1+t*p)
def physicalArea (r z r' z' : ℝ) := r/z^2*sqrt (r'^2+z'^2)
def lag (t p : ℝ) := sqrt (1+ang t*p^2)/t^2

theorem ang_pos {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : 0<ang t :=
  sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by norm_num))

theorem angular_velocity {t : ℝ} : HasDerivAt ang (-2*t) t := by
  apply (((hasDerivAt_id' t).fun_pow 2).const_sub 1).congr_deriv; ring

theorem chart_radial_derivative {u : ℝ→ℝ} {t p : ℝ} (ht : t∈Ioo (0:ℝ) 1) (U : HasDerivAt u p t) :
    HasDerivAt (fun v=>rho v (u v)) (radialVelocity t (u t) p) t := by
  apply ((U.exp).fun_mul (angular_velocity.sqrt (ang_pos ht).ne')).congr_deriv
  have s := sq_sqrt (ang_pos ht).le
  unfold radialVelocity
  field_simp [(sqrt_pos.mpr (ang_pos ht)).ne']; linear_combination p*s

theorem chart_depth_derivative {u : ℝ→ℝ} {t p : ℝ} (U : HasDerivAt u p t) :
    HasDerivAt (fun v=>depth v (u v)) (depthVelocity t (u t) p) t := by
  apply (U.exp.fun_mul (hasDerivAt_id' t)).congr_deriv; unfold depthVelocity; ring

theorem tangent_gram {t u p : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    ang t*((radialVelocity t u p)^2+(depthVelocity t u p)^2)=(exp u)^2*(1+ang t*p^2) := by
  have A := ang_pos ht
  unfold radialVelocity depthVelocity
  rw [div_pow,sq_sqrt A.le]
  field_simp [A.ne']; unfold ang; ring

theorem true_rotation_area {t u p : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    physicalArea (rho t u) (depth t u) (radialVelocity t u p) (depthVelocity t u p)=lag t p := by
  have A := ang_pos ht
  have B : 0<1+ang t*p^2 := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg A.le (sq_nonneg _))
  have E : sqrt (ang t)*sqrt ((radialVelocity t u p)^2+(depthVelocity t u p)^2)=exp u*sqrt (1+ang t*p^2) := by
    rw [←sqrt_mul A.le,tangent_gram ht,sqrt_mul (sq_nonneg _),sqrt_sq (exp_pos _).le]
  unfold physicalArea rho depth lag
  rw [mul_pow]; field_simp [ht.1.ne',(exp_pos u).ne']; exact E

theorem scale_dilation (t u c : ℝ) :
    rho t (u+c)=exp c*rho t u ∧ depth t (u+c)=exp c*depth t u := by
  simp only [rho,depth,exp_add]; constructor <;> ring

theorem meridian_shell (t u : ℝ) (I : t∈Icc (0:ℝ) 1) :
    (rho t u)^2+(depth t u)^2=exp (2*u) := by
  have A : 0≤ang t := sub_nonneg.mpr (pow_le_one₀ I.1 I.2)
  rw [show 2*u=u+u by ring,exp_add]
  simp only [rho,depth,mul_pow,sq_sqrt A]; unfold ang; ring

theorem boundary_radius (u : ℝ) : rho 0 u=exp u ∧ depth 0 u=0 := by simp [rho,depth,ang]

theorem waist_regular {t u : ℝ} (I : t∈Ioo (0:ℝ) 1) :
    0<rho t u ∧ 0<depth t u := ⟨mul_pos (exp_pos _) (sqrt_pos.mpr (ang_pos I)),mul_pos (exp_pos _) I.1⟩

#print axioms true_rotation_area
end AdS4CFT3.AnnularRT
