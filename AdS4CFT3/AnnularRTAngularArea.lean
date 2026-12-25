import AdS4CFT3.AnnularRTFluxBarrier
import AdS4CFT3.AnnularRTGlobalIsometry

/-!
# Actual Gram area for an angle-dependent annular graph

With height and logarithmic radius both varying in angle, the s-tangent
and angle-tangent need not be orthogonal. The extra area over a meridian
is the square of their polar-coordinate Jacobian divided by 1−t².
This is computed from the physical H³ metric, not imposed as a
nonnegative correction in the definition of the surface area.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def cylindricalPoint (r z φ : ℝ) : UpperCoord := ⟨r*cos φ,r*sin φ,z⟩
def spinTangent (r φ dr dz dφ : ℝ) : UpperCoord :=
  ⟨dr*cos φ-r*sin φ*dφ,dr*sin φ+r*cos φ*dφ,dz⟩
def polarPoint (t u φ : ℝ) := cylindricalPoint (rho t u) (depth t u) φ
def polarTangent (t u φ v w k : ℝ) := spinTangent (rho t u) φ (paramRhoV t u v w) (paramDepthV t u v w) k

theorem true_polar_tangent {t u φ : ℝ→ℝ} {s v w k : ℝ} (I : t s∈Ioo (0:ℝ) 1)
    (T : HasDerivAt t v s) (U : HasDerivAt u w s) (P : HasDerivAt φ k s) :
    VelocityAt (fun x=>polarPoint (t x) (u x) (φ x)) (polarTangent (t s) (u s) (φ s) v w k) s := by
  have R := param_rho_d I T U
  refine ⟨?_,?_,param_depth_d T U⟩
  · apply (R.fun_mul ((hasDerivAt_cos _).comp s P)).congr_deriv
    unfold polarTangent spinTangent; dsimp; ring
  · apply (R.fun_mul ((hasDerivAt_sin _).comp s P)).congr_deriv
    unfold polarTangent spinTangent; dsimp; ring

theorem spinning_inner (r φ v z k x b j : ℝ) :
    dot3 (spinTangent r φ v z k) (spinTangent r φ x b j)=v*x+r^2*k*j+z*b := by
  unfold dot3 spinTangent; dsimp
  linear_combination (norm:=ring_nf) (v*x+r^2*k*j)*(sin_sq_add_cos_sq φ)

theorem polar_plane_inner {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u v w x y : ℝ) :
    paramRhoV t u v w*paramRhoV t u x y+paramDepthV t u v w*paramDepthV t u x y=
      exp u^2*(w*y+v*x/ang t) := by
  calc _ = exp u^2*((ang t*w-t*v)*(ang t*y-t*x)/sqrt (ang t)^2+(v+t*w)*(x+t*y)) := by
             unfold paramRhoV paramDepthV; ring
       _ = _ := by rw [sq_sqrt (ang_pos I).le]; field_simp [(ang_pos I).ne']; unfold ang; ring

def polarInner (t v w k x y j : ℝ) := (w*y+v*x/ang t+ang t*k*j)/t^2

theorem polar_metric {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u φ v w k x y j : ℝ) :
    hyperMetric (polarPoint t u φ) (polarTangent t u φ v w k) (polarTangent t u φ x y j)=polarInner t v w k x y j := by
  unfold hyperMetric polarTangent; rw [spinning_inner]
  change (paramRhoV t u v w*paramRhoV t u x y+rho t u^2*k*j+paramDepthV t u v w*paramDepthV t u x y)/(exp u*t)^2=_
  rw [show paramRhoV t u v w*paramRhoV t u x y+rho t u^2*k*j+paramDepthV t u v w*paramDepthV t u x y=
    (paramRhoV t u v w*paramRhoV t u x y+paramDepthV t u v w*paramDepthV t u x y)+rho t u^2*k*j by ring,polar_plane_inner I]
  unfold rho polarInner; rw [mul_pow,sq_sqrt (ang_pos I).le]
  field_simp [(exp_pos u).ne',I.1.ne',(ang_pos I).ne'] <;> ring

def angularGram (t v w x y : ℝ) := v^2+ang t*w^2+(w*x-v*y)^2/ang t
def angleCost (t v w x y : ℝ) := sqrt (angularGram t v w x y)/t^2

theorem gram_identity {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (v w x y : ℝ) :
    polarInner t v w 0 v w 0*polarInner t x y 1 x y 1-(polarInner t v w 0 x y 1)^2=
      angularGram t v w x y/(t^2)^2 := by
  unfold polarInner angularGram; field_simp [(ang_pos I).ne',I.1.ne'] <;> ring

theorem true_angle_area {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u φ v w x y : ℝ) :
    areaGram (polarPoint t u φ) (polarTangent t u φ v w 0) (polarTangent t u φ x y 1)=angleCost t v w x y := by
  unfold areaGram; simp only [polar_metric I]; rw [gram_identity I]
  have n : 0≤angularGram t v w x y := add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (ang_pos I).le (sq_nonneg _)))
    (div_nonneg (sq_nonneg _) (ang_pos I).le)
  rw [sqrt_div n,sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg _)]; rfl

theorem angular_fiber_lower {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (v w x y : ℝ) :
    meridianLength t v w≤angleCost t v w x y := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sqrt_le_sqrt; unfold angularGram
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (ang_pos I).le)

theorem angular_fiber_equal_iff {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (v w x y : ℝ) :
    angleCost t v w x y=meridianLength t v w ↔ w*x=v*y := by
  have n : 0≤v^2+ang t*w^2 := add_nonneg (sq_nonneg _) (mul_nonneg (ang_pos I).le (sq_nonneg _))
  have d : 0≤(w*x-v*y)^2/ang t := div_nonneg (sq_nonneg _) (ang_pos I).le
  unfold angleCost meridianLength angularGram
  rw [div_left_inj' (pow_ne_zero 2 I.1.ne'),sqrt_inj (n.trans (le_add_of_nonneg_right d)) n]
  constructor
  · intro h; have z : (w*x-v*y)^2/ang t=0 := by linarith
    rcases div_eq_zero_iff.mp z with e|e
    · nlinarith only [e,sq_nonneg (w*x-v*y)]
    · exact ((ang_pos I).ne' e).elim
  · intro h; simp [h]

#print axioms true_angle_area
#print axioms angular_fiber_equal_iff
end AdS4CFT3.AnnularRT
