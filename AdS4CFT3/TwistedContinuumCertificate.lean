import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Sharp continuum lower certificate for the genuine Bethe saddle
The clipped angular test gives the continuum cellwise lower bound and singles
out a uniform radial density. This statement does not assume that a microscopic
sequence has this limit; that requires the independent finite saddle estimates.
-/

namespace AdS4CFT3.TwistedContinuumCertificate
open Real Set MeasureTheory
open scoped Topology
noncomputable section

def L : ℝ := Real.pi / Real.sqrt 2
def rho0 : ℝ := 1 / (Real.pi * Real.sqrt 2)
def mu : ℝ := Real.pi^2 / (4 * Real.sqrt 2)
def b (x : ℝ) : ℝ := max (-Real.pi/4) (min (Real.pi/4) (x/(2*Real.sqrt 2)))
def m (a : ℝ) : ℝ := Real.pi/2 * ((Real.pi/2)^2-a^2)

private theorem sq_sqrt_two : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
private theorem sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
theorem L_pos : 0 < L := div_pos Real.pi_pos sqrt_two_pos
theorem rho0_pos : 0 < rho0 := div_pos one_pos (mul_pos Real.pi_pos sqrt_two_pos)

theorem b_inside {x : ℝ} (hl : -L ≤ x) (hr : x ≤ L) :
    b x = x / (2*Real.sqrt 2) := by
  have hd : 0 < 2*Real.sqrt 2 := by positivity
  have hL : L = Real.pi / 4 * (2*Real.sqrt 2) := by
    unfold L; field_simp [sqrt_two_pos.ne']; nlinarith [sq_sqrt_two]
  unfold b
  rw [min_eq_right ((div_le_iff₀ hd).2 (by rwa [← hL])),
      max_eq_right ((le_div_iff₀ hd).2 (by rw [neg_div, neg_mul, ← hL]; exact hl))]
theorem b_right {x : ℝ} (hx : L ≤ x) : b x = Real.pi/4 := by
  have hd : 0 < 2*Real.sqrt 2 := by positivity
  have hL : L = Real.pi / 4 * (2*Real.sqrt 2) := by
    unfold L; field_simp [sqrt_two_pos.ne']; nlinarith [sq_sqrt_two]
  unfold b
  rw [min_eq_left ((le_div_iff₀ hd).2 (by rwa [← hL])), max_eq_right]
  linarith [Real.pi_pos]
theorem b_left {x : ℝ} (hx : x ≤ -L) : b x = -Real.pi/4 := by
  have hd : 0 < 2*Real.sqrt 2 := by positivity
  have hL : L = Real.pi / 4 * (2*Real.sqrt 2) := by
    unfold L; field_simp [sqrt_two_pos.ne']; nlinarith [sq_sqrt_two]
  have H : x/(2*Real.sqrt 2) ≤ -Real.pi/4 :=
    (div_le_iff₀ hd).2 (by rw [neg_div, neg_mul, ← hL]; exact hx)
  unfold b
  rw [min_eq_right (H.trans (by linarith [Real.pi_pos])), max_eq_left H]

theorem mass_inside {x : ℝ} (hl : -L ≤ x) (hr : x ≤ L) :
    m (2*b x) = Real.pi/2 * ((Real.pi/2)^2-x^2/2) := by
  rw [b_inside hl hr]; unfold m
  field_simp [sqrt_two_pos.ne']
  rw [sq_sqrt_two]
  <;> ring
theorem mass_right {x : ℝ} (hx : L ≤ x) : m (2*b x) = 0 := by
  rw [b_right hx]; unfold m; ring
theorem mass_left {x : ℝ} (hx : x ≤ -L) : m (2*b x) = 0 := by
  rw [b_left hx]; unfold m; ring

theorem mass_nonneg (x : ℝ) : 0 ≤ m (2*b x) := by
  have h1 : -Real.pi/4 ≤ b x := le_max_left .. 
  have h2 : b x ≤ Real.pi/4 :=
    max_le (by linarith [Real.pi_pos]) (min_le_left ..)
  unfold m
  apply mul_nonneg (by positivity)
  nlinarith [mul_nonneg (show 0 ≤ Real.pi/2 - 2*b x by linarith) (show 0 ≤ Real.pi/2 + 2*b x by linarith)]
theorem mass_pos {x : ℝ} (hx : x ∈ Ioo (-L) L) : 0 < m (2*b x) := by
  rw [b_inside hx.1.le hx.2.le]
  have hp : 0 < Real.pi / 2 - 2*(x/(2*Real.sqrt 2)) := by
    have h : x/(2*Real.sqrt 2) < Real.pi/4 := (div_lt_iff₀ (by positivity)).2 (by
      have hL : L = Real.pi/4*(2*Real.sqrt 2) := by unfold L; field_simp [sqrt_two_pos.ne']; nlinarith [sq_sqrt_two]
      rw [← hL]; exact hx.2)
    linarith
  have hn : 0 < Real.pi / 2 + 2*(x/(2*Real.sqrt 2)) := by
    have h : -Real.pi/4 < x/(2*Real.sqrt 2) := (lt_div_iff₀ (by positivity)).2 (by
      have hL : L = Real.pi/4*(2*Real.sqrt 2) := by unfold L; field_simp [sqrt_two_pos.ne']; nlinarith [sq_sqrt_two]
      rw [neg_div, neg_mul, ← hL]; exact hx.1)
    linarith
  unfold m
  apply mul_pos (by positivity)
  nlinarith [mul_pos hp hn]

def penalty (x : ℝ) : ℝ := Real.pi/4 * max (|x|-L) 0
theorem penalty_nonneg (x : ℝ) : 0 ≤ penalty x := mul_nonneg (by positivity) (le_max_right ..)

theorem linear_certificate (x : ℝ) :
    x*b x + 2*rho0*m (2*b x) = mu + penalty x := by
  by_cases hr : L ≤ x
  · rw [mass_right hr, b_right hr]
    unfold penalty
    rw [abs_of_nonneg (L_pos.le.trans hr), max_eq_left (sub_nonneg.2 hr)]
    unfold mu L
    field_simp [sqrt_two_pos.ne']
    ring
  by_cases hl : x ≤ -L
  · rw [mass_left hl, b_left hl]
    have hx : x ≤ 0 := hl.trans (by linarith [L_pos])
    unfold penalty
    rw [abs_of_nonpos hx, max_eq_left (by linarith)]
    unfold mu L
    field_simp [sqrt_two_pos.ne']
    ring
  have hl' : -L ≤ x := le_of_not_ge hl
  have hr' : x ≤ L := le_of_not_ge hr
  rw [mass_inside hl' hr', b_inside hl' hr']
  have h : |x| ≤ L := abs_le.2 ⟨hl',hr'⟩
  unfold penalty
  rw [max_eq_right (sub_nonpos.2 h)]
  unfold rho0 mu
  field_simp [sqrt_two_pos.ne', Real.pi_ne_zero]
  <;> ring

theorem pointwise (x ρ : ℝ) :
    x*b x*ρ + m (2*b x)*ρ^2 =
      mu*ρ - rho0^2*m (2*b x) + m (2*b x)*(ρ-rho0)^2 + penalty x*ρ := by
  have h := congrArg (fun a : ℝ => a*ρ) (linear_certificate x)
  linear_combination h

def background (x : ℝ) : ℝ := rho0^2 * m (2*b x)
def polynomialBackground (x : ℝ) : ℝ :=
  rho0^2 * (Real.pi/2 * ((Real.pi/2)^2 - x^2/2))

theorem background_indicator : background = (Icc (-L) L).indicator polynomialBackground := by
  funext x
  by_cases hx : x ∈ Icc (-L) L
  · rw [indicator_of_mem hx]; unfold background polynomialBackground
    rw [mass_inside hx.1 hx.2]
  · rw [indicator_of_notMem hx]; unfold background
    by_cases hl : x ≤ -L
    · rw [mass_left hl, mul_zero]
    · have hr : L ≤ x := by
        by_contra h
        exact hx ⟨le_of_not_ge hl, le_of_not_ge h⟩
      rw [mass_right hr, mul_zero]

theorem background_integrable : Integrable background := by
  rw [background_indicator]
  have hc : Continuous polynomialBackground := by unfold polynomialBackground; fun_prop
  exact (hc.integrableOn_Icc (μ := volume) (a := -L) (b := L)).integrable_indicator measurableSet_Icc

theorem background_integral : (∫ x, background x) = mu - Real.pi^2/(6*Real.sqrt 2) := by
  rw [background_indicator, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [L_pos])]
  let P := fun x : ℝ => rho0^2 * (Real.pi/2 * ((Real.pi/2)^2*x - x^3/6))
  have hD (x : ℝ) : HasDerivAt P (polynomialBackground x) x := by
    have h := (((hasDerivAt_id x).const_mul ((Real.pi/2)^2)).sub
      (((hasDerivAt_id x).pow 3).div_const 6)).const_mul (Real.pi/2)
    convert h.const_mul (rho0^2) using 1 <;> simp [P, polynomialBackground, Pi.pow_apply] <;> ring <;> simp
  have hI : IntervalIntegrable polynomialBackground volume (-L) L :=
    (show Continuous polynomialBackground from by unfold polynomialBackground; fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x) hI]
  unfold P rho0 mu L
  field_simp [sqrt_two_pos.ne', Real.pi_ne_zero]
  rw [show (Real.sqrt 2)^4 = ((Real.sqrt 2)^2)^2 by ring, sq_sqrt_two]
  norm_num

def energy (ρ : ℝ → ℝ) (x : ℝ) : ℝ := x*b x*ρ x + m (2*b x)*(ρ x)^2
def loss (ρ : ℝ → ℝ) (x : ℝ) : ℝ := m (2*b x)*(ρ x-rho0)^2 + penalty x*ρ x

theorem loss_nonneg (ρ : ℝ → ℝ) {x : ℝ} (h : 0 ≤ ρ x) : 0 ≤ loss ρ x :=
  add_nonneg (mul_nonneg (mass_nonneg x) (sq_nonneg _))
    (mul_nonneg (penalty_nonneg x) h)

theorem energy_decomposition (ρ : ℝ → ℝ) (hi : Integrable ρ) (hnorm : (∫ x, ρ x) = 1)
    (hloss : Integrable (loss ρ)) :
    (∫ x, energy ρ x) = Real.pi^2/(6*Real.sqrt 2) + ∫ x, loss ρ x := by
  have hp : energy ρ = fun x => mu*ρ x - background x + loss ρ x := by
    funext x
    unfold energy background loss
    linarith [pointwise x (ρ x)]
  rw [hp]
  change (∫ x, (((fun x => mu*ρ x) - background) + loss ρ) x) = _
  rw [integral_add' ((hi.const_mul mu).sub background_integrable) hloss,
      integral_sub' (hi.const_mul mu) background_integrable,
      integral_const_mul, hnorm, background_integral]
  ring

theorem global_lower (ρ : ℝ → ℝ) (hi : Integrable ρ) (hnorm : (∫ x, ρ x) = 1)
    (hρ : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hloss : Integrable (loss ρ)) :
    Real.pi^2/(6*Real.sqrt 2) ≤ ∫ x, energy ρ x := by
  rw [energy_decomposition ρ hi hnorm hloss]
  have h : 0 ≤ ∫ x, loss ρ x := integral_nonneg_of_ae (hρ.mono fun _ h => loss_nonneg ρ h)
  linarith

theorem equality_iff (ρ : ℝ → ℝ) (hi : Integrable ρ) (hnorm : (∫ x, ρ x) = 1)
    (hρ : ∀ᵐ x ∂volume, 0 ≤ ρ x) (hloss : Integrable (loss ρ)) :
    (∫ x, energy ρ x) = Real.pi^2/(6*Real.sqrt 2) ↔
      ∀ᵐ x ∂volume, (x ∈ Ioo (-L) L → ρ x = rho0) ∧ (L < |x| → ρ x = 0) := by
  rw [energy_decomposition ρ hi hnorm hloss, add_eq_left]
  have hnn : 0 ≤ᵐ[volume] loss ρ := hρ.mono fun _ h => loss_nonneg ρ h
  rw [integral_eq_zero_iff_of_nonneg_ae hnn hloss]
  constructor
  · intro hz
    filter_upwards [hz, hρ] with x hx h
    change loss ρ x = 0 at hx
    have h1 : 0 ≤ m (2*b x)*(ρ x-rho0)^2 := mul_nonneg (mass_nonneg x) (sq_nonneg _)
    have h2 : 0 ≤ penalty x*ρ x := mul_nonneg (penalty_nonneg x) h
    unfold loss at hx
    constructor
    · intro hmem
      have heq : m (2*b x)*(ρ x-rho0)^2 = 0 := by linarith
      have hz2 := (mul_eq_zero.mp heq).resolve_left (mass_pos hmem).ne'
      nlinarith
    · intro hmem
      have hp : 0 < penalty x := mul_pos (by positivity) (lt_of_lt_of_le (sub_pos.2 hmem) (le_max_left ..))
      have heq : penalty x*ρ x = 0 := by linarith
      exact (mul_eq_zero.mp heq).resolve_left hp.ne'
  · intro hz
    filter_upwards [hz] with x hx
    change loss ρ x = 0
    unfold loss
    have ha : m (2*b x)*(ρ x-rho0)^2 = 0 := by
      by_cases hm : x ∈ Ioo (-L) L
      · rw [hx.1 hm]; ring
      · by_cases hl : x ≤ -L
        · rw [mass_left hl, zero_mul]
        · have hr : L ≤ x := by
            by_contra hh
            exact hm ⟨lt_of_not_ge hl, lt_of_not_ge hh⟩
          rw [mass_right hr, zero_mul]
    have hb : penalty x*ρ x = 0 := by
      by_cases hp : L < |x|
      · rw [hx.2 hp, mul_zero]
      · unfold penalty
        rw [max_eq_right (sub_nonpos.2 (le_of_not_gt hp)), mul_zero, zero_mul]
    rw [ha,hb,add_zero]

#print axioms pointwise
#print axioms background_integral
#print axioms equality_iff

end
end AdS4CFT3.TwistedContinuumCertificate
