import AdS4CFT3.GlobalKG
import AdS4CFT3.SphereRotation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Actual separated global scalar wave equation
The angular differential operator is the true second-derivative rotation
operator on sphere functions from SphereRotation. Here the time and
radial derivatives are actual complex-valued ordinary derivatives, and
the normalized global AdS Klein–Gordon expression is checked for
separable functions. This does not assert spectral completeness.
-/
namespace AdS4CFT3.GlobalWave
open GlobalSpectrum CartesianHarmonics SphereRotation
open scoped BigOperators Topology Polynomial
open MeasureTheory
open Filter
noncomputable section

def phase (ω t : ℝ) : ℂ := Complex.exp (-Complex.I * (ω:ℂ) * (t:ℂ))

theorem phase_hasDerivAt (ω t : ℝ) :
    HasDerivAt (phase ω) ((-Complex.I*(ω:ℂ))*phase ω t) t := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp ((-Complex.I*(ω:ℂ))*z))
      ((-Complex.I*(ω:ℂ))*Complex.exp ((-Complex.I*(ω:ℂ))*(t:ℂ))) (t:ℂ) := by
    have hd := (Complex.hasDerivAt_exp ((-Complex.I*(ω:ℂ))*(t:ℂ))).comp (t:ℂ)
      ((hasDerivAt_id (t:ℂ)).const_mul (-Complex.I*(ω:ℂ)))
    convert hd using 1
    · rfl
    · simp [id]; ring
  exact h.comp_ofReal

theorem phase_deriv (ω : ℝ) :
    deriv (phase ω) = fun t => (-Complex.I*(ω:ℂ))*phase ω t := by
  funext t
  exact (phase_hasDerivAt ω t).deriv

theorem phase_second (ω t : ℝ) :
    deriv (deriv (phase ω)) t = -(ω:ℂ)^2*phase ω t := by
  rw [phase_deriv, deriv_const_mul_field, phase_deriv]
  calc
    _ = (-Complex.I)*(-Complex.I)*(ω:ℂ)^2*phase ω t := by ring
    _ = _ := by rw [neg_mul_neg, Complex.I_mul_I]; ring

def separated (ω : ℝ) (r : ℝ → ℝ) (Y : TwoSphere → ℂ)
    (t ρ : ℝ) (x : TwoSphere) : ℂ := phase ω t * (r ρ:ℂ) * Y x

def normalizedKG (μ : ℝ) (u : ℝ → ℝ → TwoSphere → ℂ)
    (t ρ : ℝ) (x : TwoSphere) : ℂ :=
  deriv (deriv (fun q => u t q x)) ρ +
    (2/(Real.sin ρ*Real.cos ρ):ℂ) * deriv (fun q => u t q x) ρ -
    deriv (deriv (fun q => u q ρ x)) t -
    angularOperator (u t ρ) x / (Real.sin ρ:ℂ)^2 -
    (μ:ℂ)/(Real.cos ρ:ℂ)^2 * u t ρ x

theorem angular_const_mul (a : ℂ) (f : TwoSphere → ℂ) (x : TwoSphere) :
    angularOperator (fun y => a*f y) x = a*angularOperator f x := by
  unfold angularOperator
  simp_rw [deriv_const_mul_field']
  simp only [← Finset.mul_sum]
  ring

theorem radial_cast_deriv {r : ℝ → ℝ} {ρ : ℝ}
    (hr : DifferentiableAt ℝ r ρ) :
    deriv (fun q => (r q:ℂ)) ρ = Complex.ofReal (deriv r ρ) :=
  hr.hasDerivAt.ofReal_comp.deriv

theorem radial_cast_second {r : ℝ → ℝ} {ρ : ℝ}
    (hr : ∀ᶠ q in 𝓝 ρ, DifferentiableAt ℝ r q)
    (hrr : DifferentiableAt ℝ (deriv r) ρ) :
    deriv (deriv (fun q => (r q:ℂ))) ρ = Complex.ofReal (deriv (deriv r) ρ) := by
  have he : deriv (fun q => (r q:ℂ)) =ᶠ[𝓝 ρ] fun q => Complex.ofReal (deriv r q) := by
    filter_upwards [hr] with q hq
    exact radial_cast_deriv hq
  rw [he.deriv_eq]
  exact hrr.hasDerivAt.ofReal_comp.deriv

theorem separated_klein_gordon (Δ ω : ℝ) (l : ℕ) (r : ℝ→ℝ) (Y : TwoSphere→ℂ)
    (t ρ : ℝ) (x : TwoSphere)
    (hr : ∀ᶠ q in 𝓝 ρ, DifferentiableAt ℝ r q)
    (hrr : DifferentiableAt ℝ (deriv r) ρ)
    (hY : ∀ y, angularOperator Y y = (l:ℂ)*(l+1)*Y y)
    (hKG : rhoOperator Δ ω l r ρ = 0) :
    normalizedKG (Δ*(Δ-3)) (separated ω r Y) t ρ x = 0 := by
  have hr0 := Filter.Eventually.self_of_nhds hr
  unfold normalizedKG separated
  have hrad1 : (fun q => phase ω t * (r q:ℂ) * Y x) =
      fun q => (phase ω t*Y x)*(r q:ℂ) := by funext q; ring
  have htime : (fun q => phase ω q * (r ρ:ℂ)*Y x) =
      fun q => ((r ρ:ℂ)*Y x)*phase ω q := by funext q; ring
  rw [hrad1, htime]
  simp only [deriv_const_mul_field', deriv_const_mul_field, radial_cast_second hr hrr,
    radial_cast_deriv hr0, phase_second]
  rw [angular_const_mul, hY]
  have hc := congrArg (fun a : ℝ => (a:ℂ)) hKG
  simp only [rhoOperator, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Complex.ofReal_zero] at hc
  push_cast at hc ⊢
  norm_num at hc ⊢
  linear_combination (phase ω t*Y x)*hc


def radialMode (Δ : ℝ) (l : ℕ) (p : ℝ[X]) (ρ : ℝ) : ℝ :=
    prefactor Δ l (radialX ρ) * p.eval (radialX ρ)

theorem radialMode_regular (Δ : ℝ) (l : ℕ) (p : ℝ[X]) (ρ : ℝ)
    (hs : Real.sin ρ ≠ 0) (hc : Real.cos ρ ≠ 0) :
    (∀ᶠ q in 𝓝 ρ, DifferentiableAt ℝ (radialMode Δ l p) q) ∧
      DifferentiableAt ℝ (deriv (radialMode Δ l p)) ρ := by
  have hx : radialX ρ ∈ Set.Ioo (0:ℝ) 1 := by
    unfold radialX
    constructor
    · positivity
    · nlinarith [Real.sin_sq_add_cos_sq ρ, sq_pos_of_ne_zero hc]
  let f : ℝ → ℝ := fun y => prefactor Δ l y*p.eval y
  have hf (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      DifferentiableAt ℝ f t :=
    ((prefactor_hasDerivAt Δ l ht.1 ht.2).mul (p.hasDerivAt t)).differentiableAt
  have heq : deriv f =ᶠ[𝓝 (radialX ρ)] fun y =>
      deriv (prefactor Δ l) y * p.eval y + prefactor Δ l y * p.derivative.eval y := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
    have hW := prefactor_hasDerivAt Δ l hy.1 hy.2
    rw [hW.deriv]
    exact (hW.mul (p.hasDerivAt y)).deriv
  have hf2 : DifferentiableAt ℝ (deriv f) (radialX ρ) := by
    have hW := prefactor_hasDerivAt Δ l hx.1 hx.2
    have hW2 := prefactor_second Δ l hx.1 hx.2
    have hh := (hW2.mul (p.hasDerivAt (radialX ρ))).add
      (hW.mul (p.derivative.hasDerivAt (radialX ρ)))
    exact (hh.congr_of_eventuallyEq heq).differentiableAt
  have hnear : ∀ᶠ t in 𝓝 ρ, radialX t ∈ Set.Ioo (0:ℝ) 1 :=
    (radialX_deriv ρ).continuousAt (IsOpen.mem_nhds isOpen_Ioo hx)
  have hder : deriv (radialMode Δ l p) =ᶠ[𝓝 ρ] fun q =>
      deriv f (radialX q) * (2*Real.sin q*Real.cos q) := by
    filter_upwards [hnear] with q hq
    exact ((hf _ hq).hasDerivAt.comp q (radialX_deriv q)).deriv
  constructor
  · filter_upwards [hnear] with q hq
    exact ((hf _ hq).hasDerivAt.comp q (radialX_deriv q)).differentiableAt
  · have ht : HasDerivAt (fun t => 2*Real.sin t*Real.cos t)
        (2*(1-2*Real.sin ρ^2)) ρ := by
      have he : deriv radialX = fun t => 2*Real.sin t*Real.cos t := by
        funext t; exact (radialX_deriv t).deriv
      rw [← he]
      exact radialX_second ρ
    have hd := (hf2.hasDerivAt.comp ρ (radialX_deriv ρ)).mul ht
    exact (hd.congr_of_eventuallyEq hder).differentiableAt

/-- Genuine complex separated solutions of the KK-normalized free
Klein–Gordon equation, with polynomial branch and finite radial norm.
The angular functions and their eigenvalues have already been built
from actual curves on the sphere, not stipulated. -/
theorem global_wave_mode_exists (Δ : ℝ) (hΔ : 1/2 < Δ) (l N : ℕ) (m : ℤ)
    (hm : m.natAbs ≤ l) :
    ∃ p : ℝ[X], p.coeff 0 = 1 ∧ p.coeff N ≠ 0 ∧
      IntervalIntegrable (normWeight Δ l p) MeasureTheory.volume 0 1 ∧
      ∀ t ρ : ℝ, Real.sin ρ ≠ 0 → Real.cos ρ ≠ 0 → ∀ x : TwoSphere,
      normalizedKG (Δ*(Δ-3))
        (separated (Δ+l+2*N) (radialMode Δ l p)
          (restrictSphere (cartesianHarmonic m l))) t ρ x = 0 := by
  have hΔ0 : 0 < Δ := by linarith
  have hB : 0 < paramB Δ (Δ+l+2*N) l := by unfold paramB; positivity
  obtain ⟨p,h0,hN,_,hODE⟩ := global_mode_original_coordinate hB (rfl : Δ+l+2*N = _)
  refine ⟨p,h0,hN,mode_radial_normalizable Δ l p hΔ,?_⟩
  intro t ρ hs hc x
  obtain ⟨hr,hrr⟩ := radialMode_regular Δ l p ρ hs hc
  exact separated_klein_gordon Δ (Δ+l+2*N) l _ _ t ρ x hr hrr
    (sphere_eigenfunction l m hm).2 (hODE ρ hs hc)

end
end AdS4CFT3.GlobalWave
#print axioms AdS4CFT3.GlobalWave.separated_klein_gordon

#print axioms AdS4CFT3.GlobalWave.global_wave_mode_exists
