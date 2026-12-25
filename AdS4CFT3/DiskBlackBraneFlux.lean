import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Exact radial disk momentum in the planar AdS₄ black brane

In polar graph gauge, `z/R = exp(u) t` and `ρ/R = exp(u) sqrt(1-t²)`.
Write `p=u'`, `k=m exp(3u) t³`.  At fixed height the area density is the
square root of a positive definite quadratic in the slope, divided by
`t²`. Here we compute both derivatives of the exact (not expanded)
area, the strictly positive slope Hessian and the sharp momentum cone.
After unfolding, the radicand is the metric determinant used in the
archived small-mass disk calculation.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

/-- Blackening is `1-load`; `m` is the dimensionless parameter `M R³`. -/
def load (m t u : ℝ) : ℝ := m * exp (3*u) * t^3

def ang (t : ℝ) : ℝ := 1-t^2

/-- This factor is the inverse-slope denominator before normalization. -/
def taper (t k : ℝ) : ℝ := 1-ang t*k

def coeffA (t k : ℝ) : ℝ := ang t * taper t k / (1-k)
def coeffB (t k : ℝ) : ℝ := ang t * t * k / (1-k)
def coeffC (t k : ℝ) : ℝ := (1-t^2*k) / (1-k)

/-- Squared numerator of the proper radial area. -/
def gram (t k p : ℝ) : ℝ :=
  ang t*(1+t*p)^2/(1-k)+(ang t*p-t)^2

def lagrangian (t k p : ℝ) : ℝ := sqrt (gram t k p)/t^2

/-- The conjugate momentum in the (u') direction. -/
def momentum (t k p : ℝ) : ℝ :=
  (coeffA t k*p+coeffB t k)/(t^2*sqrt (gram t k p))

/-- Variation of the Lagrangian with respect to the log radius at fixed slope. -/
def force (t k p : ℝ) : ℝ :=
  3*k*ang t*(1+t*p)^2/(2*t^2*(1-k)^2*sqrt (gram t k p))

theorem gram_quadratic {t k : ℝ} (hk : k ≠ 1) (p : ℝ) :
    gram t k p = coeffA t k*p^2+2*coeffB t k*p+coeffC t k := by
  unfold gram coeffA coeffB coeffC taper ang
  field_simp [sub_ne_zero.mpr (Ne.symm hk)] <;> ring

theorem gram_discriminant {t k : ℝ} (hk : k ≠ 1) :
    coeffA t k * coeffC t k-(coeffB t k)^2 = ang t/(1-k) := by
  unfold coeffA coeffB coeffC taper ang
  field_simp [sub_ne_zero.mpr (Ne.symm hk)] <;> ring

theorem gram_legendre {t k : ℝ} (hk : k ≠ 1) (p : ℝ) :
    coeffA t k * gram t k p-(coeffA t k*p+coeffB t k)^2 =
      ang t/(1-k) := by
  rw [gram_quadratic hk, ←gram_discriminant hk]
  ring

theorem ang_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < ang t := by
  unfold ang
  exact sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by norm_num))

theorem taper_alt (t k : ℝ) : taper t k = t^2 + ang t*(1-k) := by
  unfold taper ang
  ring

theorem taper_pos {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) :
    0 < taper t k := by
  rw [taper_alt]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (ang_pos ht) (sub_pos.mpr hk))

theorem coeffA_pos {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) :
    0 < coeffA t k := by
  exact div_pos (mul_pos (ang_pos ht) (taper_pos ht hk)) (sub_pos.mpr hk)

theorem gram_pos {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) (p : ℝ) :
    0 < gram t k p := by
  have D := div_pos (ang_pos ht) (sub_pos.mpr hk)
  have L := gram_legendre (t:=t) hk.ne p
  have H : 0 < coeffA t k * gram t k p := by linarith [sq_nonneg (coeffA t k*p+coeffB t k)]
  exact pos_of_mul_pos_right H (coeffA_pos ht hk).le

theorem denom_pos {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) (p : ℝ) :
    0 < t^2*sqrt (gram t k p) :=
  mul_pos (sq_pos_of_pos ht.1) (sqrt_pos.mpr (gram_pos ht hk p))

/-- Exact loss from the lightlike boundary of the Legendre image. -/
theorem momentum_gap {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) (p : ℝ) :
    coeffA t k - (t^2 * momentum t k p)^2 =
      ang t/((1-k)*gram t k p) := by
  let Q := sqrt (gram t k p)
  have hQ : Q^2 = gram t k p := sq_sqrt (gram_pos ht hk p).le
  have hp : Q ≠ 0 := (sqrt_pos.mpr (gram_pos ht hk p)).ne'
  have h₀ : t ≠ 0 := ht.1.ne'
  have hf : 1-k ≠ 0 := (sub_pos.mpr hk).ne'
  have eq : t^2*momentum t k p = (coeffA t k*p+coeffB t k)/Q := by
    unfold momentum Q
    field_simp [h₀]
  rw [eq,div_pow,hQ]
  rw [sub_div' (gram_pos ht hk p).ne', gram_legendre hk.ne]
  field_simp [hf, (gram_pos ht hk p).ne']

theorem momentum_cone {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) (p : ℝ) :
    (t^2 * momentum t k p)^2 < coeffA t k := by
  have L := momentum_gap ht hk p
  have D := div_pos (ang_pos ht) (mul_pos (sub_pos.mpr hk) (gram_pos ht hk p))
  linarith

/-- Derivative of the true norm before taking the square root. -/
theorem gram_slope {t k : ℝ} (hk : k < 1) (p : ℝ) :
    HasDerivAt (gram t k) (2*(coeffA t k*p+coeffB t k)) p := by
  rw [show gram t k = (fun x => coeffA t k*x^2+2*coeffB t k*x+coeffC t k)
      from funext (gram_quadratic hk.ne)]
  apply (((((hasDerivAt_id' p).fun_pow 2).const_mul (coeffA t k)).fun_add
    ((hasDerivAt_id' p).const_mul (2*coeffB t k))).add_const (coeffC t k)).congr_deriv
  ring

theorem lagrangian_slope {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) (p : ℝ) :
    HasDerivAt (lagrangian t k) (momentum t k p) p := by
  apply (((gram_slope hk p).sqrt (gram_pos ht hk p).ne').div_const (t^2)).congr_deriv
  unfold momentum
  field_simp [ht.1.ne', (sqrt_pos.mpr (gram_pos ht hk p)).ne'] <;> ring

/-- The *exact* slope Hessian, positive for every finite slope outside the horizon. -/
def stiffness (t k p : ℝ) : ℝ :=
  (ang t/(1-k))/(t^2*gram t k p*sqrt (gram t k p))

theorem momentum_slope {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) (p : ℝ) :
    HasDerivAt (momentum t k) (stiffness t k p) p := by
  have g := gram_pos ht hk p
  have h := (gram_slope hk p).sqrt g.ne'
  have hN := ((hasDerivAt_id' p).const_mul (coeffA t k)).add_const (coeffB t k)
  apply (hN.fun_div (h.const_mul (t^2)) (denom_pos ht hk p).ne').congr_deriv
  let Q := sqrt (gram t k p)
  have hQ : Q^2 = gram t k p := sq_sqrt g.le
  have hp : Q ≠ 0 := (sqrt_pos.mpr g).ne'
  have L := gram_legendre (t:=t) hk.ne p
  unfold stiffness
  rw [← L, ← hQ, Real.sqrt_sq (show 0 ≤ Q from sqrt_nonneg _)]
  change (coeffA t k * 1 * (t^2*Q) - (coeffA t k*p+coeffB t k) *
    (t^2*(2*(coeffA t k*p+coeffB t k)/(2*Q))))/(t^2*Q)^2 =
    (coeffA t k*Q^2-(coeffA t k*p+coeffB t k)^2)/(t^2*Q^2*Q)
  field_simp [hp,ht.1.ne'] <;> ring

theorem stiffness_pos {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) (p : ℝ) :
    0 < stiffness t k p := by
  exact div_pos (div_pos (ang_pos ht) (sub_pos.mpr hk))
    (mul_pos (mul_pos (sq_pos_of_pos ht.1) (gram_pos ht hk p)) (sqrt_pos.mpr (gram_pos ht hk p)))

theorem momentum_strictMono {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k < 1) :
    StrictMono (momentum t k) := by
  apply strictMono_of_deriv_pos
  intro p
  rw [(momentum_slope ht hk p).deriv]
  exact stiffness_pos ht hk p

theorem dload (m t u : ℝ) :
    HasDerivAt (load m t) (3*load m t u) u := by
  apply (((((hasDerivAt_id' u).const_mul 3).exp).const_mul m).mul_const (t^3)).congr_deriv
  unfold load
  ring

theorem gram_height {m t u : ℝ} (hk : load m t u < 1) (p : ℝ) :
    HasDerivAt (fun y => gram t (load m t y) p)
      (3*load m t u*ang t*(1+t*p)^2/(1-load m t u)^2) u := by
  let N := ang t*(1+t*p)^2
  apply (((hasDerivAt_const u N).fun_div ((dload m t u).const_sub 1)
    (sub_pos.mpr hk).ne').add_const ((ang t*p-t)^2)).congr_deriv
  unfold N
  ring

theorem lagrangian_height {m t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : load m t u < 1) (p : ℝ) :
    HasDerivAt (fun y => lagrangian t (load m t y) p)
      (force t (load m t u) p) u := by
  apply (((gram_height hk p).sqrt (gram_pos ht hk p).ne').div_const (t^2)).congr_deriv
  unfold force
  field_simp [ht.1.ne', (sub_pos.mpr hk).ne', (sqrt_pos.mpr (gram_pos ht hk p)).ne'] <;> ring

theorem force_nonneg {t k : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k) (p : ℝ) :
    0 ≤ force t k p := by
  unfold force
  have h := (ang_pos ht).le
  positivity

theorem axis_gram (k p : ℝ) : gram 1 k p=1 := by
  simp [gram,ang]

theorem axis_momentum (k p : ℝ) : momentum 1 k p=0 := by
  simp [momentum, coeffA, coeffB, ang]

#print axioms gram_legendre
#print axioms lagrangian_height
#print axioms momentum_cone
#print axioms momentum_strictMono
end AdS4CFT3.DiskThermal.BlackBrane
