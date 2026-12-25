import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripSeries
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusResidualSum
import Mathlib.Analysis.Complex.Convex
/-!
# True original horizon equation at every real Fourier frequency

The residual of the convergent sums is holomorphic in frequency
on a connected half-plane. The physical recurrence already proves
that this residual is identically zero near zero frequency; the
complex identity principle gives the actual ODE across the entire
half-plane. This reuses the proven zero residual rather than
repeating its polynomial calculations.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Metric Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

lemma incoming_analyticAt_of_differentiableOn {f : ℂ→ℂ} {a : ℝ} {s : ℂ}
    (F : DifferentiableOn ℂ f (incomingOpenHalfStrip a)) (S : s ∈ incomingOpenHalfStrip a) :
    AnalyticAt ℂ f s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(incomingOpenHalfStrip_open a).mem_nhds S] with z Z
  exact F.differentiableAt ((incomingOpenHalfStrip_open a).mem_nhds Z)

lemma incomingOpenHalfStrip_zero {a : ℝ} (hot : a < 3) :
    (0:ℂ) ∈ incomingOpenHalfStrip a := by
  have P := frob_kappa_pos hot
  change -hotKappa a/4 < (0:ℂ).re
  rw [Complex.zero_re]
  linarith

theorem incoming_actual_complex_ODE {a K c : ℝ} (hot : a < 3) {s H x : ℂ}
    (S : s ∈ incomingOpenHalfStrip a) (X : ‖x‖ ≤ frobRadius a K c) :
    ((hotKappa a:ℂ)*x+(hotF₂ a:ℂ)*x^2+(hotF₃ a:ℂ)*x^3+(hotF₄ a:ℂ)*x^4)*
      frobSecond a K c s H x+
      ((hotKappa a:ℂ)+2*(hotF₂ a:ℂ)*x+3*(hotF₃ a:ℂ)*x^2+
      4*(hotF₄ a:ℂ)*x^3+2*s)*frobFirst a K c s H x-
      ((hotV₀ a K c:ℂ)+(hotV₁ a c:ℂ)*x+(hotV₂ a:ℂ)*x^2)*frobField a K c s H x=0 := by
  let u := (hotKappa a:ℂ)*x+(hotF₂ a:ℂ)*x^2+(hotF₃ a:ℂ)*x^3+(hotF₄ a:ℂ)*x^4
  let v := (hotKappa a:ℂ)+2*(hotF₂ a:ℂ)*x+3*(hotF₃ a:ℂ)*x^2+4*(hotF₄ a:ℂ)*x^3
  let w := (hotV₀ a K c:ℂ)+(hotV₁ a c:ℂ)*x+(hotV₂ a:ℂ)*x^2
  let f := fun z:ℂ => u*frobSecond a K c z H x+(v+2*z)*frobFirst a K c z H x-w*frobField a K c z H x
  have F : DifferentiableOn ℂ f (incomingOpenHalfStrip a) := by
    exact (((incoming_second_holomorphic hot X).const_mul u).add
      ((((differentiable_id.const_mul 2).const_add v).differentiableOn).mul
        (incoming_first_holomorphic hot X))).sub ((incoming_field_holomorphic hot X).const_mul w)
  have FA : AnalyticOnNhd ℂ f (incomingOpenHalfStrip a) :=
    fun z Z => incoming_analyticAt_of_differentiableOn F Z
  have E : f =ᶠ[𝓝 (0:ℂ)] (fun _ => 0) := by
    have B : ball (0:ℂ) (hotKappa a/4) ∈ 𝓝 (0:ℂ) :=
      ball_mem_nhds _ (by have P := frob_kappa_pos hot; positivity)
    filter_upwards [B] with z Z
    have N : ‖z‖ < hotKappa a/4 := by simpa only [mem_ball,dist_zero_right] using Z
    exact frob_actual_complex_ODE hot (H:=H) (frobDisk_mem_of_norm_lt N) X
  have U : IsPreconnected (incomingOpenHalfStrip a) :=
    (convex_halfSpace_re_gt (-hotKappa a/4)).isPreconnected
  exact FA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const U
    (incomingOpenHalfStrip_zero hot) E S

/-- Actual derivative of a normally convergent holomorphic term family.
This factorization is useful for both physical differentiated series. -/
lemma incoming_shifted_derivative {R : ℝ} {f : ℕ→ℂ→ℂ} {g : ℕ→ℂ→ℂ}
    {m : ℕ→ℝ} (M : Summable m)
    (A : ∀n, Differentiable ℂ (f n))
    (B : ∀n z, z ∈ ball (0:ℂ) R → ‖f n z‖ ≤ m n)
    (Z : ∀z, deriv (f 0) z = 0)
    (T : ∀n z, deriv (f (n+1)) z = g n z)
    {x : ℂ} (X : x ∈ ball (0:ℂ) R) :
    HasDerivAt (fun z => ∑'n, f n z) (∑'n,g n x) x := by
  have D : ∀n,DifferentiableOn ℂ (f n) (ball (0:ℂ) R) :=
    fun n => (A n).differentiableOn
  have H := Complex.hasSum_deriv_of_summable_norm M D isOpen_ball B X
  have E : deriv (fun z => ∑'n,f n z) x = ∑'n,g n x := by
    rw [←H.tsum_eq,H.summable.tsum_eq_zero_add,Z,zero_add]
    exact tsum_congr (fun n => T n x)
  rw [←E]
  exact ((Complex.differentiableOn_tsum_of_summable_norm M D isOpen_ball B).differentiableAt
    (isOpen_ball.mem_nhds X)).hasDerivAt

theorem incoming_radial_derivatives {a K c : ℝ} (hot : a < 3) {s H x : ℂ}
    (S : s ∈ incomingHalfStrip a) (X : x ∈ ball (0:ℂ) (frobRadius a K c)) :
    HasDerivAt (frobField a K c s H) (frobFirst a K c s H x) x ∧
      HasDerivAt (frobFirst a K c s H) (frobSecond a K c s H x) x := by
  constructor
  · exact incoming_shifted_derivative (frob_majorant_summable a K c H 0)
      (frob_term_radial_holomorphic a K c s H)
      (fun n z Z => incoming_term_bound hot S (frob_radial_ball_norm Z) n)
      (frobTerm_deriv_zero a K c s H) (fun n z => frobTerm_deriv_succ a K c s H z n) X
  · exact incoming_shifted_derivative (frob_majorant_summable a K c H 1)
      (frob_first_term_radial_holomorphic a K c s H)
      (fun n z Z => incoming_first_bound hot S (frob_radial_ball_norm Z) n)
      (frobFirstTerm_deriv_zero a K c s H) (fun n z => frobFirstTerm_deriv_succ a K c s H z n) X

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
