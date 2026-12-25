import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic
/-!
# Radial separation bounds the full four-flavor scattering derivative

A tiny angle-to-wall clearance can make the *self* derivative huge.
For distinct colors the real radial separation gives a different,
angle-uniform regulator. The estimates below control the real drift as
well as the dissipation, directly for the two-pole hyperbolic kernel;
a bound only on its imaginary part would not control the mixed Hessian.
-/
noncomputable section
namespace AdS4CFT3.Twisted.KernelClearance
open Complex

def point (s q : ℝ) : ℂ := (s:ℂ)-(q:ℂ)*I

def pole (c : ℝ) (z : ℂ) : ℂ := Complex.sinh z+(c:ℂ)*I

def channel (c : ℝ) (s q : ℝ) : ℂ := Complex.cosh (point s q)/pole c (point s q)

def score (a b : ℝ) (s q : ℝ) : ℂ := channel b s q-channel (-a) s q

theorem sinh_parts (s q : ℝ) :
    Complex.sinh (point s q) = ((Real.sinh s*Real.cos q:ℝ):ℂ)-
      ((Real.cosh s*Real.sin q:ℝ):ℂ)*I := by
  simp only [point,Complex.sinh_sub,Complex.sinh_mul_I,Complex.cosh_mul_I,Complex.ofReal_mul,
    Complex.ofReal_sinh,Complex.ofReal_cosh,Complex.ofReal_cos,Complex.ofReal_sin]
  ring

theorem cosh_parts (s q : ℝ) :
    Complex.cosh (point s q) = ((Real.cosh s*Real.cos q:ℝ):ℂ)-
      ((Real.sinh s*Real.sin q:ℝ):ℂ)*I := by
  simp only [point,Complex.cosh_sub,Complex.sinh_mul_I,Complex.cosh_mul_I,Complex.ofReal_mul,
    Complex.ofReal_sinh,Complex.ofReal_cosh,Complex.ofReal_cos,Complex.ofReal_sin]
  ring

theorem numerator_square (s q : ℝ) :
    ‖Complex.cosh (point s q)‖^2=(Real.cosh s)^2-(Real.sin q)^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,cosh_parts]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,sub_zero,Complex.sub_im,Complex.mul_I_im,zero_sub]
  linear_combination (Real.cosh s)^2*(Real.sin_sq_add_cos_sq q) -
    (Real.sin q)^2*(Real.cosh_sq_sub_sinh_sq s)

theorem numerator_cap (s q : ℝ) : ‖Complex.cosh (point s q)‖≤Real.cosh s := by
  have h := numerator_square s q
  nlinarith [norm_nonneg (Complex.cosh (point s q)),Real.cosh_pos s,sq_nonneg (Real.sin q)]

theorem denominator_floor (c s q : ℝ) (hc : 0≤Real.cos q) :
    Real.sinh |s| *Real.cos q ≤ ‖pole c (point s q)‖ := by
  have r : (pole c (point s q)).re=Real.sinh s*Real.cos q := by
    simp only [pole,sinh_parts,Complex.add_re,Complex.mul_I_re,Complex.sub_re,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,sub_zero,add_zero]
  have u := Complex.abs_re_le_norm (pole c (point s q))
  simpa [r,abs_mul,abs_of_nonneg hc,Real.abs_sinh] using u

theorem coth_gap {x δ : ℝ} (hδ : 0<δ) (h : δ≤x) :
    Real.cosh x ≤ (1+δ⁻¹)*Real.sinh x := by
  have sx : δ≤Real.sinh x := h.trans (Real.self_le_sinh_iff.mpr (hδ.le.trans h))
  have E : Real.exp (-x)≤1 := by
    rw [Real.exp_le_one_iff];linarith
  have m : 1≤δ⁻¹*Real.sinh x := by
    rw [inv_mul_eq_div,le_div_iff₀ hδ,one_mul];exact sx
  nlinarith only [E,Real.cosh_sub_sinh (x:=x),m]

theorem channel_separated {s q δ γ : ℝ} (hδ : 0<δ) (hs : δ≤|s|)
    (hγ : 0<γ) (hq : γ≤Real.cos q) (c : ℝ) :
    ‖channel c s q‖≤(1+δ⁻¹)/γ := by
  have sh := Real.sinh_pos_iff.mpr (hδ.trans_le hs)
  have pos := mul_pos sh (hγ.trans_le hq)
  have df := denominator_floor c s q (hγ.le.trans hq)
  have den := pos.trans_le df
  have num : ‖Complex.cosh (point s q)‖≤(1+δ⁻¹)*Real.sinh |s| :=
    (numerator_cap s q).trans (by simpa using coth_gap hδ hs)
  rw [channel,norm_div,div_le_iff₀ den]
  calc
    _ ≤ (1+δ⁻¹)*Real.sinh |s| := num
    _ = ((1+δ⁻¹)/γ)*(Real.sinh |s| *γ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hq sh.le).trans df) (by positivity)

/-- Valid as two distinct sites approach either chemical wall.
No upper bound on the diagonal kernel is involved. -/
theorem score_separated {s q δ γ : ℝ} (hδ : 0<δ) (hs : δ≤|s|)
    (hγ : 0<γ) (hq : γ≤Real.cos q) (a b : ℝ) :
    ‖score a b s q‖ ≤ 2*(1+δ⁻¹)/γ := by
  calc
    _ ≤ ‖channel b s q‖ + ‖channel (-a) s q‖ := norm_sub_le _ _
    _ ≤ (1+δ⁻¹)/γ + (1+δ⁻¹)/γ :=
      add_le_add (channel_separated hδ hs hγ hq b) (channel_separated hδ hs hγ hq (-a))
    _ = _ := by ring

theorem diagonal_channel (c q : ℝ) (h : c≠Real.sin q) :
    channel c 0 q= (-I)*((Real.cos q/(c-Real.sin q):ℝ):ℂ) := by
  have d : (c:ℂ)-(Real.sin q:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have E : pole c (point 0 q) = ((c-Real.sin q:ℝ):ℂ)*I := by
    simp [pole,sinh_parts];ring
  rw [channel,E,cosh_parts]
  simp only [Real.cosh_zero,one_mul,Real.sinh_zero,zero_mul,Complex.ofReal_zero,sub_zero,
    Complex.ofReal_div,Complex.ofReal_sub]
  field_simp [d]
  linear_combination (Real.cos q:ℂ)*Complex.I_sq

theorem diagonal_dissipation (a b q : ℝ) (lower : 0<a+Real.sin q) (upper : 0<b-Real.sin q) :
    -(score a b 0 q).im = Real.cos q*((b-Real.sin q)⁻¹+(a+Real.sin q)⁻¹) := by
  rw [score,diagonal_channel _ _ (by linarith),diagonal_channel _ _ (by linarith)]
  simp only [Complex.sub_im,Complex.mul_im,Complex.neg_re,Complex.I_re,neg_zero,zero_mul,
    Complex.neg_im,Complex.I_im,Complex.ofReal_re,neg_one_mul,zero_add]
  rw [show -a-Real.sin q= -(a+Real.sin q) by ring,div_neg]
  ring

theorem diagonal_window {a b q δ γ : ℝ} (hδ : 0<δ) (hγ : 0<γ)
    (cq : γ≤Real.cos q) (xl : δ≤a+Real.sin q) (xu : δ≤b-Real.sin q)
    (al : a≤1) (bl : b≤1) :
    γ ≤ -(score a b 0 q).im ∧ -(score a b 0 q).im ≤ 2/δ := by
  have l := hδ.trans_le xl
  have u := hδ.trans_le xu
  rw [diagonal_dissipation a b q l u]
  have capl : a+Real.sin q≤2 := by linarith [Real.sin_le_one q]
  have capu : b-Real.sin q≤2 := by linarith [Real.neg_one_le_sin q]
  have L : (2:ℝ)⁻¹ ≤ (a+Real.sin q)⁻¹ := inv_anti₀ l capl
  have U : (2:ℝ)⁻¹ ≤ (b-Real.sin q)⁻¹ := inv_anti₀ u capu
  have Q := add_le_add (inv_anti₀ hδ xu) (inv_anti₀ hδ xl)
  constructor
  · have one : 1≤(b-Real.sin q)⁻¹+(a+Real.sin q)⁻¹ := by linarith
    exact cq.trans (by simpa using mul_le_mul_of_nonneg_left one (hγ.trans_le cq).le)
  · have z := mul_le_mul (Real.cos_le_one q) Q (by positivity) zero_le_one
    exact z.trans_eq (by ring)

#print axioms score_separated
#print axioms diagonal_window
end AdS4CFT3.Twisted.KernelClearance
