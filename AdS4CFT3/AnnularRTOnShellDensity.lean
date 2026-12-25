import AdS4CFT3.AnnularRTConnectedProfile

/-!
# Induced area along the connected catenoid, including the smooth waist

Differentiate both coordinates of the actual regular curve. The angular
density reduces to √A/(a sin²s √B) without ever dividing by cos s, so
the formula includes the turning point s=π/2. Subtracting the elementary
1/(a sin²s) boundary divergence leaves a manifestly finite density
−1/[a √B(√A+√B)]. This cancellation is exact at every interior point.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def paramRhoV (t u v w : ℝ) := exp u*(ang t*w-t*v)/sqrt (ang t)
def paramDepthV (t u v w : ℝ) := exp u*(v+t*w)
def actualDensity (a u s : ℝ) := physicalArea (surfaceRadius a u s) (surfaceDepth a u s)
  (deriv (surfaceRadius a u) s) (deriv (surfaceDepth a u) s)
def rawSurface (a s : ℝ) := sqrt (gapA a s)/(a*sin s^2*sqrt (gapB a s))
def finiteSurface (a s : ℝ) := -1/(a*sqrt (gapB a s)*(sqrt (gapA a s)+sqrt (gapB a s)))

theorem param_rho_d {t u : ℝ→ℝ} {s v w : ℝ} (tI : t s∈Ioo (0:ℝ) 1) (D : HasDerivAt t v s) (U : HasDerivAt u w s) :
    HasDerivAt (fun x=>rho (t x) (u x)) (paramRhoV (t s) (u s) v w) s := by
  apply (U.exp.fun_mul ((angular_velocity.comp s D).sqrt (ang_pos tI).ne')).congr_deriv
  simp only [Function.comp_apply]; unfold paramRhoV; field_simp [(sqrt_pos.mpr (ang_pos tI)).ne']
  linear_combination w*(sq_sqrt (ang_pos tI).le)

theorem param_depth_d {t u : ℝ→ℝ} {s v w : ℝ} (D : HasDerivAt t v s) (U : HasDerivAt u w s) :
    HasDerivAt (fun x=>depth (t x) (u x)) (paramDepthV (t s) (u s) v w) s := by
  apply (U.exp.fun_mul D).congr_deriv; unfold paramDepthV; ring

theorem param_area {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u v w : ℝ) :
    physicalArea (rho t u) (depth t u) (paramRhoV t u v w) (paramDepthV t u v w)=sqrt (v^2+ang t*w^2)/t^2 := by
  have A := ang_pos I
  have gram : ang t*((paramRhoV t u v w)^2+(paramDepthV t u v w)^2)=exp u^2*(v^2+ang t*w^2) := by
    unfold paramRhoV paramDepthV; rw [div_pow,sq_sqrt A.le]; field_simp [A.ne']; unfold ang; ring
  have E : sqrt (ang t)*sqrt ((paramRhoV t u v w)^2+(paramDepthV t u v w)^2)=exp u*sqrt (v^2+ang t*w^2) := by
    rw [←sqrt_mul A.le,gram,sqrt_mul (sq_nonneg _),sqrt_sq (exp_pos _).le]
  unfold physicalArea rho depth; rw [mul_pow]; field_simp [I.1.ne',(exp_pos u).ne']; exact E

theorem waist_speed_gram {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (s : ℝ) :
    (tVelocity a s)^2+ang (zeta a s)*(waistSpeed a s)^2=a^2*gapA a s/gapB a s := by
  have g := (ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s)
  have b := zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s)
  rw [gapA_chart]
  unfold tVelocity waistSpeed
  simp only [div_pow,mul_pow,sq_sqrt (ang_pos A).le,sq_sqrt g.le,sq_sqrt b.le]
  field_simp [g.ne',b.ne']; unfold gapB gapA ang
  linear_combination (norm:=ring_nf) a^2*(1+(1-a^2)*sin s^2)*(sin_sq_add_cos_sq s)

theorem actual_area_density {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) π) (u : ℝ) :
    actualDensity a u s=rawSurface a s := by
  have T := zeta_interior A S
  have D := tVelocity_is_derivative a s
  have U := profile_d A u s
  have X := (param_rho_d T D U).deriv
  have Z := (param_depth_d D U).deriv
  change deriv (surfaceRadius a u) s=_ at X
  change deriv (surfaceDepth a u) s=_ at Z
  rw [actualDensity,X,Z,surfaceRadius,surfaceDepth,param_area T,waist_speed_gram A,sqrt_div' _ (gapB_one (Ioo_subset_Icc_self A) s |>.trans' zero_le_one),sqrt_mul (sq_nonneg _),sqrt_sq A.1.le]
  unfold rawSurface zeta; field_simp [A.1.ne',(sin_pos_of_pos_of_lt_pi S.1 S.2).ne',(sqrt_pos.mpr (zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s))).ne']

theorem renormalized_integrand {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) π) :
    rawSurface a s-1/(a*sin s^2)=finiteSurface a s := by
  have g := (ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s)
  have b := zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s)
  have sum := add_pos (sqrt_pos.mpr g) (sqrt_pos.mpr b)
  have sg := sq_sqrt g.le; have sb := sq_sqrt b.le
  have E : gapA a s-gapB a s= -(sin s^2) := by unfold gapA gapB ang; ring
  unfold rawSurface finiteSurface; field_simp [A.1.ne',(sin_pos_of_pos_of_lt_pi S.1 S.2).ne',(sqrt_pos.mpr b).ne',sum.ne']
  linear_combination (norm:=ring_nf) sg-sb+E

theorem finiteSurface_cont {a : ℝ} (A : a∈Ioo (0:ℝ) 1) : Continuous (finiteSurface a) := by
  have g : Continuous (gapA a) := continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))
  have b : Continuous (gapB a) := continuous_const.add (continuous_const.mul (continuous_sin.pow 2))
  apply continuous_const.div ((continuous_const.mul b.sqrt).mul (g.sqrt.add b.sqrt))
  intro s; have bp := sqrt_pos.mpr (zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s))
  exact (mul_pos (mul_pos A.1 bp) (add_pos_of_nonneg_of_pos (sqrt_nonneg _) bp)).ne'

#print axioms actual_area_density
#print axioms renormalized_integrand
end AdS4CFT3.AnnularRT
