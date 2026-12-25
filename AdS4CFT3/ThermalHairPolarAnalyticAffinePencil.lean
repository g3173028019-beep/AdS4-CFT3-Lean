import AdS4CFT3.ThermalHairPolarFrozenNormalInverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Resolving a genuinely coupled three-path horizon update

The archived center contraction is affine in the three regular normal
paths. Its size estimate at one frequency gives an open spectral
neighborhood of invertibility, not just a pointwise Banach fixed point.
The first frequency derivative satisfies the inhomogeneous differentiated
coupled system with the *same* resolvent. This construction is off-shell
until its update and drive are identified with the EKG rows.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def resolvent (A : ℂ→Op E) (z : ℂ) := Ring.inverse (1-A z)
def selected (A : ℂ→Op E) (f : ℂ→E) (z : ℂ) := resolvent A z (f z)

theorem resolves_equation {A : ℂ→Op E} {z : ℂ} (n : IsUnit (1-A z)) (f : E) :
    resolvent A z f=f+A z (resolvent A z f) := by
  let q:=resolvent A z f
  have eq:(1-A z : Op E) q=f:=by
    change ((1-A z)*Ring.inverse (1-A z)) f=f
    rw [Ring.mul_inverse_cancel _ n];rfl
  change q-A z q=f at eq
  exact sub_eq_iff_eq_add.mp eq

theorem no_other_fixed {A : ℂ→Op E} {z : ℂ} (n : IsUnit (1-A z)) {f q : E} (e : q=f+A z q) :
    q=resolvent A z f := by
  have j:(1-A z : Op E) q=f:=sub_eq_iff_eq_add.mpr e
  calc q=(Ring.inverse (1-A z)*(1-A z)) q:=by rw [Ring.inverse_mul_cancel _ n];rfl
       _=resolvent A z f:=by change (Ring.inverse (1-A z)) ((1-A z) q)=(Ring.inverse (1-A z)) f;rw [j]

theorem analytic_selected {A : ℂ→Op E} {f : ℂ→E} {z₀ : ℂ} (a : AnalyticAt ℂ A z₀)
    (f₀ : AnalyticAt ℂ f z₀) (h : IsUnit (1-A z₀)) : AnalyticAt ℂ (selected A f) z₀ := by
  have i:AnalyticAt ℂ Ring.inverse (1-A z₀):=analyticAt_inverse h.unit
  have c:AnalyticAt ℂ (fun z=>(1:Op E)-A z) z₀:=analyticAt_const.sub a
  have q:AnalyticAt ℂ (resolvent A) z₀:=AnalyticAt.comp (f:=fun z : ℂ=>(1:Op E)-A z) (x:=z₀) i c
  exact (q.contDiffAt.clm_apply f₀.contDiffAt).analyticAt

theorem center_bound_window {A : ℂ→Op E} {z₀ : ℂ} (a : AnalyticAt ℂ A z₀) (k : ‖A z₀‖<1) :
    ∀ᶠ z in 𝓝 z₀,IsUnit (1-A z) :=
  (show AnalyticAt ℂ (fun z=>(1:Op E)-A z) z₀ from analyticAt_const.sub a).continuousAt.eventually (Units.isOpen.mem_nhds (IsUnit.one_sub_of_norm_lt_one k))

theorem unique_analytic_horizon {A : ℂ→Op E} {f : ℂ→E} {z₀ : ℂ} (a : AnalyticAt ℂ A z₀)
    (f₀ : AnalyticAt ℂ f z₀) (k : ‖A z₀‖<1) :
    AnalyticAt ℂ (selected A f) z₀ ∧ ∀ᶠ z in 𝓝 z₀,∃! q : E,q=f z+A z q := by
  refine ⟨analytic_selected a f₀ (IsUnit.one_sub_of_norm_lt_one k),?_⟩
  filter_upwards [center_bound_window a k] with z n
  exact ⟨selected A f z,resolves_equation n (f z),fun q h=>no_other_fixed n h⟩

theorem exact_first_frequency_derivative {A : ℂ→Op E} {f : ℂ→E} {z₀ : ℂ} (a : AnalyticAt ℂ A z₀)
    (f₀ : AnalyticAt ℂ f z₀) (k : ‖A z₀‖<1) :
    deriv (selected A f) z₀=resolvent A z₀ (deriv f z₀+deriv A z₀ (selected A f z₀)) := by
  have n:=IsUnit.one_sub_of_norm_lt_one k
  have w:=analytic_selected a f₀ n
  have ev:(selected A f)=ᶠ[𝓝 z₀] fun z=>f z+A z (selected A f z):=by
    filter_upwards [center_bound_window a k] with z h using resolves_equation h (f z)
  have j:=(f₀.differentiableAt.hasDerivAt.fun_add (a.differentiableAt.hasDerivAt.clm_apply w.differentiableAt.hasDerivAt)).congr_of_eventuallyEq ev
  have v:=w.differentiableAt.hasDerivAt.unique j
  apply no_other_fixed n
  simpa only [add_assoc] using v

/-- The CP48 contraction estimate is on differences of the affine
step, so it directly controls the bounded linear part at the center. -/
theorem norm_from_affine_estimate (T : Op E) (drive : E) {c : ℝ} (cp : 0≤c)
    (h : ∀x y : E,‖(drive+T x)-(drive+T y)‖≤c*‖x-y‖) : ‖T‖≤c := by
  apply T.opNorm_le_bound cp
  intro x
  simpa only [map_zero,add_zero,sub_zero,add_sub_cancel_left] using h x 0

#print axioms unique_analytic_horizon
#print axioms exact_first_frequency_derivative
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
