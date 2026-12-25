import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Global AdS₄ hypergeometric spectral quantization
Exact coefficient recurrence for the regular hypergeometric branch.
We prove polynomial-termination quantization, not completeness of all
normalizable radial modes. The radial reduction to this recurrence is
a separate geometric/ODE prerequisite.
-/
namespace AdS4CFT3.GlobalSpectrum

noncomputable section

def paramA (Δ ω : ℝ) (l : ℕ) : ℝ := (Δ+l-ω)/2
def paramB (Δ ω : ℝ) (l : ℕ) : ℝ := (Δ+l+ω)/2
def paramC (l : ℕ) : ℝ := l + 3/2

/-- Hypergeometric coefficients with normalization c₀=1. -/
def coeff (a b c : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ((a+n)*(b+n)/((n+1)*(c+n))) * coeff a b c n

theorem coeff_zero : coeff a b c 0 = 1 := rfl
theorem coeff_succ (a b c : ℝ) (n : ℕ) :
    coeff a b c (n+1) = ((a+n)*(b+n)/((n+1)*(c+n))) * coeff a b c n := rfl

theorem coefficient_equation (a b c : ℝ) (hc : 0 < c) (n : ℕ) :
    ((n:ℝ)+1)*(c+n)*coeff a b c (n+1) =
      (a+n)*(b+n)*coeff a b c n := by
  rw [coeff_succ]
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hcn : 0 < c+n := by positivity
  field_simp

theorem coeff_tail_zero (a b c : ℝ) {n : ℕ}
    (hz : coeff a b c n = 0) (m : ℕ) :
    coeff a b c (n+m) = 0 := by
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    rw [Nat.add_succ, coeff_succ, ih, mul_zero]

/-- Degree n, i.e. the n-th coefficient is nonzero but the next coefficient
vanishes, forces one hypergeometric numerator parameter to equal -n. -/
theorem exact_termination {a b c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : coeff a b c n ≠ 0) :
    coeff a b c (n+1) = 0 ↔ a = -(n:ℝ) ∨ b = -(n:ℝ) := by
  have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
  have hcn : c+n ≠ 0 := by positivity
  rw [coeff_succ, mul_eq_zero, or_iff_left hn, div_eq_zero_iff, or_iff_left (mul_ne_zero hn1 hcn), mul_eq_zero]
  constructor
  · rintro (ha|hb)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (ha|hb)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

theorem exact_global_frequency {Δ ω : ℝ} {l n : ℕ}
    (hB : 0 < paramB Δ ω l)
    (hn : coeff (paramA Δ ω l) (paramB Δ ω l) (paramC l) n ≠ 0)
    (hz : coeff (paramA Δ ω l) (paramB Δ ω l) (paramC l) (n+1) = 0) :
    ω = Δ + l + 2*n := by
  have hc : 0 < paramC l := by unfold paramC; positivity
  have h := (exact_termination hc hn).1 hz
  rcases h with ha | hb
  · unfold paramA at ha; linarith
  · have hnr : 0 ≤ (n:ℝ) := by positivity
    linarith


theorem normalized_solution_unique {a b c : ℝ} (hc : 0 < c)
    (f : ℕ → ℝ) (h0 : f 0 = 1)
    (hrec : ∀ j : ℕ, ((j:ℝ)+1)*(c+j)*f (j+1) = (a+j)*(b+j)*f j) :
    ∀ j : ℕ, f j = coeff a b c j := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hj : 0 < ((j:ℝ)+1)*(c+j) := by positivity
    have h := hrec j
    rw [ih] at h
    have he := coefficient_equation a b c hc j
    exact mul_left_cancel₀ hj.ne' (h.trans he.symm)

theorem coefficient_nonzero {a b c : ℝ} (hc : 0 < c) (n : ℕ)
    (ha : ∀ j : ℕ, j < n → a+(j:ℝ) ≠ 0)
    (hb : ∀ j : ℕ, j < n → b+(j:ℝ) ≠ 0) :
    coeff a b c n ≠ 0 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    have h2 : c+n ≠ 0 := by positivity
    rw [coeff_succ]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (ha n (Nat.lt_succ_self n))
      (hb n (Nat.lt_succ_self n))) (mul_ne_zero h1 h2))
      (ih (fun j hj => ha j (Nat.lt_trans hj (Nat.lt_succ_self n)))
        (fun j hj => hb j (Nat.lt_trans hj (Nat.lt_succ_self n))))

theorem global_frequency_iff_termination {Δ ω : ℝ} {l n : ℕ}
    (hB : 0 < paramB Δ ω l) :
    ω = Δ+l+2*n ↔
      coeff (paramA Δ ω l) (paramB Δ ω l) (paramC l) n ≠ 0 ∧
      coeff (paramA Δ ω l) (paramB Δ ω l) (paramC l) (n+1) = 0 := by
  constructor
  · intro hω
    have hc : 0 < paramC l := by unfold paramC; positivity
    have ha : paramA Δ ω l = -(n:ℝ) := by unfold paramA; linarith
    have hn := coefficient_nonzero hc n (a := paramA Δ ω l) (b := paramB Δ ω l)
      (fun j hj => by
        rw [ha]
        have hjr : (j:ℝ) < n := by exact_mod_cast hj
        linarith) (fun j _ => by positivity)
    exact ⟨hn, (exact_termination hc hn).2 (Or.inl ha)⟩
  · rintro ⟨hn,hz⟩
    exact exact_global_frequency hB hn hz


open Polynomial

/-- The standard hypergeometric differential expression, acting on actual
polynomials rather than an uninterpreted coefficient-sequence relation:
x(1-x)f'' + [c-(a+b+1)x]f' - ab f. -/
def hyperOp (a b c : ℝ) (p : ℝ[X]) : ℝ[X] :=
  X * p.derivative.derivative - X * (X * p.derivative.derivative)
  + C c * p.derivative - C (a+b+1) * (X * p.derivative) - C (a*b)*p

theorem hyperOp_coeff (a b c : ℝ) (p : ℝ[X]) (n : ℕ) :
    (hyperOp a b c p).coeff n =
      ((n:ℝ)+1)*(c+n)*p.coeff (n+1) - (a+n)*(b+n)*p.coeff n := by
  rcases n with _ | _ | n
  · simp only [hyperOp, coeff_add, coeff_sub, coeff_X_mul_zero, coeff_C_mul, coeff_derivative, Nat.cast_zero, zero_add]
    ring
  · simp only [hyperOp, coeff_add, coeff_sub, coeff_X_mul, coeff_X_mul_zero, coeff_C_mul, coeff_derivative, Nat.cast_zero, Nat.cast_succ]
    ring
  · simp only [hyperOp, coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_derivative, Nat.cast_succ]
    ring

theorem hyperOp_zero_iff (a b c : ℝ) (p : ℝ[X]) :
    hyperOp a b c p = 0 ↔
      ∀ n : ℕ, ((n:ℝ)+1)*(c+n)*p.coeff (n+1) = (a+n)*(b+n)*p.coeff n := by
  constructor
  · intro h n
    have he := congrArg (fun q : ℝ[X] => q.coeff n) h
    simp only [hyperOp_coeff, Polynomial.coeff_zero] at he
    exact sub_eq_zero.mp he
  · intro h
    ext n
    simp only [hyperOp_coeff, Polynomial.coeff_zero]
    exact sub_eq_zero.mpr (h n)


open scoped BigOperators

def truncPoly (a b c : ℝ) (N : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N+1), monomial j (coeff a b c j)

theorem truncPoly_coeff (a b c : ℝ) (N j : ℕ) :
    (truncPoly a b c N).coeff j = if j ≤ N then coeff a b c j else 0 := by
  classical
  unfold truncPoly
  simp only [finsetSum_coeff, coeff_monomial]
  simp [Finsupp.single_apply, Finset.mem_range]

theorem global_polynomial_exists {Δ ω : ℝ} {l N : ℕ}
    (hB : 0 < paramB Δ ω l) (hω : ω = Δ+l+2*N) :
    ∃ p : ℝ[X], p.coeff 0 = 1 ∧ p.coeff N ≠ 0 ∧
      (∀ j : ℕ, N < j → p.coeff j = 0) ∧
      hyperOp (paramA Δ ω l) (paramB Δ ω l) (paramC l) p = 0 := by
  let a := paramA Δ ω l
  let b := paramB Δ ω l
  let c := paramC l
  have hc : 0 < c := by dsimp [c,paramC]; positivity
  have hN : coeff a b c N ≠ 0 ∧ coeff a b c (N+1) = 0 :=
    (global_frequency_iff_termination hB).1 hω
  refine ⟨truncPoly a b c N, ?_, ?_, ?_, ?_⟩
  · rw [truncPoly_coeff, ite_eq_left (Nat.zero_le N), coeff_zero]
  · rw [truncPoly_coeff, ite_eq_left (le_refl N)]
    exact hN.1
  · intro j hj
    rw [truncPoly_coeff, ite_eq_right (not_le.mpr hj)]
  · apply (hyperOp_zero_iff a b c _).2
    intro j
    have hcoeff (i : ℕ) : (truncPoly a b c N).coeff i = coeff a b c i := by
      rw [truncPoly_coeff]
      split_ifs with hi
      · rfl
      · have htail : N+1 ≤ i := by omega
        rw [← Nat.add_sub_of_le htail, coeff_tail_zero a b c hN.2]
    rw [hcoeff, hcoeff]
    exact coefficient_equation a b c hc j


/-- The reduced hypergeometric ODE has a normalized polynomial
solution of exact degree N iff the global frequency is quantized.
Existence and necessity are both expressed on actual polynomials. -/
theorem global_polynomial_iff {Δ ω : ℝ} {l N : ℕ}
    (hB : 0 < paramB Δ ω l) :
    ω = Δ+l+2*N ↔
      ∃ p : ℝ[X], p.coeff 0 = 1 ∧ p.coeff N ≠ 0 ∧
        (∀ j : ℕ, N < j → p.coeff j = 0) ∧
        hyperOp (paramA Δ ω l) (paramB Δ ω l) (paramC l) p = 0 := by
  constructor
  · exact global_polynomial_exists hB
  · rintro ⟨p,h0,hN,htail,hODE⟩
    have hc : 0 < paramC l := by unfold paramC; positivity
    have heq := normalized_solution_unique hc (a := paramA Δ ω l)
      (b := paramB Δ ω l) p.coeff h0 ((hyperOp_zero_iff _ _ _ _).1 hODE)
    apply exact_global_frequency hB
    · rw [← heq N]; exact hN
    · rw [← heq (N+1)]; exact htail _ (Nat.lt_succ_self N)


/-- Global AdS₄ radial equation in x=sin²ρ, with angular Laplacian
eigenvalue -l(l+1). Its principal coefficient follows from
(dx/dρ)²=4x(1-x). -/
def radialJet (Δ ω : ℝ) (l : ℕ) (x r r' r'' : ℝ) : ℝ :=
  4*x*(1-x)*r'' + (6-4*x)*r' +
     (ω^2-(l:ℝ)*(l+1)/x-Δ*(Δ-3)/(1-x))*r

/-- Logarithmic derivative of x^(l/2)(1-x)^(Δ/2). -/
def logPrefactor (Δ : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  (l:ℝ)/(2*x)-Δ/(2*(1-x))

def logPrefactorDeriv (Δ : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  -(l:ℝ)/(2*x^2)-Δ/(2*(1-x)^2)

/-- Algebraic conjugation of the radial differential operator. This is
an exact jet identity for arbitrary f, f', f'' after factoring out
x^(l/2)(1-x)^(Δ/2). -/
theorem radial_hypergeometric_conjugacy (Δ ω : ℝ) (l : ℕ) (x f f' f'' : ℝ)
    (hx : x ≠ 0) (h1x : 1-x ≠ 0) :
    radialJet Δ ω l x f (f'+logPrefactor Δ l x*f)
      (f'' + 2*logPrefactor Δ l x*f' +
        (logPrefactor Δ l x^2+logPrefactorDeriv Δ l x)*f) =
    4*(x*(1-x)*f''+(paramC l-(paramA Δ ω l+paramB Δ ω l+1)*x)*f'
      -paramA Δ ω l*paramB Δ ω l*f) := by
  unfold radialJet logPrefactor logPrefactorDeriv paramA paramB paramC
  field_simp
  ring


open Filter
open scoped Topology

def prefactor (Δ : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  x^((l:ℝ)/2)*(1-x)^(Δ/2)

private theorem rpow_pred (x d : ℝ) (hx : 0 < x) :
    x^(d-1) = x^d/x := by
  rw [Real.rpow_sub hx]
  simp

theorem prefactor_hasDerivAt (Δ : ℝ) (l : ℕ) {x : ℝ}
    (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (prefactor Δ l) (logPrefactor Δ l x * prefactor Δ l x) x := by
  have hh : 0 < 1-x := by linarith
  have h₁ := Real.hasDerivAt_rpow_const (p := (l:ℝ)/2) (Or.inl hx.ne')
  have hinner : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num [id]
  have h₂ := (Real.hasDerivAt_rpow_const (p := Δ/2) (Or.inl hh.ne')).comp x hinner
  have h := h₁.mul h₂
  convert h using 1
  · unfold prefactor
    rfl
  · unfold logPrefactor prefactor
    simp only [Function.comp_apply]
    rw [rpow_pred x _ hx, rpow_pred (1-x) _ hh]
    field_simp
    ring

theorem logPrefactor_hasDerivAt (Δ : ℝ) (l : ℕ) {x : ℝ}
    (hx : x ≠ 0) (h1 : 1-x ≠ 0) :
    HasDerivAt (logPrefactor Δ l) (logPrefactorDeriv Δ l x) x := by
  have h₁ : HasDerivAt (fun t : ℝ => 2*t) 2 x := by
    convert (hasDerivAt_id x).const_mul (2:ℝ) using 1 <;> first | rfl | norm_num [id]
  have h₂ : HasDerivAt (fun t : ℝ => 2*(1-t)) (-2) x := by
    convert ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul (2:ℝ) using 1 <;> first | rfl | norm_num [id]
  have hd₁ := (hasDerivAt_const x (l:ℝ)).div h₁ (mul_ne_zero (by norm_num) hx)
  have hd₂ := (hasDerivAt_const x Δ).div h₂ (mul_ne_zero (by norm_num) h1)
  convert hd₁.sub hd₂ using 1
  · rfl
  · unfold logPrefactorDeriv
    field_simp
    ring

theorem prefactor_second (Δ : ℝ) (l : ℕ) {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (deriv (prefactor Δ l))
      ((logPrefactor Δ l x^2+logPrefactorDeriv Δ l x)*prefactor Δ l x) x := by
  have h1' : 1-x ≠ 0 := by linarith
  have hd := (logPrefactor_hasDerivAt Δ l hx.ne' h1').mul
    (prefactor_hasDerivAt Δ l hx h1)
  have heq : deriv (prefactor Δ l) =ᶠ[𝓝 x]
      fun y => logPrefactor Δ l y * prefactor Δ l y := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo (show x ∈ Set.Ioo (0:ℝ) 1 from ⟨hx,h1⟩)] with y hy
    exact (prefactor_hasDerivAt Δ l hy.1 hy.2).deriv
  have hder : HasDerivAt (fun y => logPrefactor Δ l y * prefactor Δ l y)
      ((logPrefactor Δ l x^2+logPrefactorDeriv Δ l x)*prefactor Δ l x) x := by
    convert hd using 1 <;> ring
  exact hder.congr_of_eventuallyEq heq


/-- Actual conjugation of real derivatives on 0<x<1. -/
theorem radial_operator_factor (Δ ω : ℝ) (l : ℕ) {x : ℝ} (hx : 0 < x)
    (h1 : x < 1) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) :
    let r := fun y => prefactor Δ l y * f y
    radialJet Δ ω l x (r x) (deriv r x) (deriv (deriv r) x) =
      4*prefactor Δ l x *
        (x*(1-x)*deriv (deriv f) x+
          (paramC l-(paramA Δ ω l+paramB Δ ω l+1)*x)*deriv f x
          -paramA Δ ω l*paramB Δ ω l*f x) := by
  dsimp only
  let W := prefactor Δ l
  let A := logPrefactor Δ l
  let B := logPrefactorDeriv Δ l
  have hw : HasDerivAt W (A x*W x) x := prefactor_hasDerivAt Δ l hx h1
  have hww : HasDerivAt (deriv W) ((A x^2+B x)*W x) x :=
    prefactor_second Δ l hx h1
  have hfirst : deriv (fun y => W y*f y) x = W x*(deriv f x+A x*f x) := by
    convert (hw.mul (hf x).hasDerivAt).deriv using 1 <;> ring
  have heq : deriv (fun y => W y*f y) =ᶠ[𝓝 x]
    fun y => deriv W y*f y+W y*deriv f y := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo (show x ∈ Set.Ioo (0:ℝ) 1 from ⟨hx,h1⟩)] with y hy
    have hyw := prefactor_hasDerivAt Δ l hy.1 hy.2
    rw [hyw.deriv]
    exact (hyw.mul (hf y).hasDerivAt).deriv
  have hsecond : deriv (deriv (fun y => W y*f y)) x =
      W x*(deriv (deriv f) x+2*A x*deriv f x+(A x^2+B x)*f x) := by
    rw [heq.deriv_eq]
    have hd := ((hww.mul (hf x).hasDerivAt).add (hw.mul (hf' x).hasDerivAt)).deriv
    rw [hw.deriv] at hd
    convert hd using 1 <;> ring
  change radialJet Δ ω l x (W x*f x) (deriv (fun y => W y*f y) x)
    (deriv (deriv (fun y => W y*f y)) x) = _
  rw [hfirst,hsecond]
  have h := radial_hypergeometric_conjugacy Δ ω l x (f x)
    (deriv f x) (deriv (deriv f) x) hx.ne' (by linarith)
  unfold radialJet at h ⊢
  calc
    _ = W x * (4*x*(1-x)*(deriv (deriv f) x+2*A x*deriv f x+(A x^2+B x)*f x)
          + (6-4*x)*(deriv f x+A x*f x)
          + (ω^2-(l:ℝ)*(l+1)/x-Δ*(Δ-3)/(1-x))*f x) := by ring
    _ = _ := by
      change _ * _ = _
      rw [show 4*x*(1-x)*(deriv (deriv f) x+2*A x*deriv f x+(A x^2+B x)*f x)
          + (6-4*x)*(deriv f x+A x*f x)
          + (ω^2-(l:ℝ)*(l+1)/x-Δ*(Δ-3)/(1-x))*f x =
        4*(x*(1-x)*deriv (deriv f) x+
          (paramC l-(paramA Δ ω l+paramB Δ ω l+1)*x)*deriv f x
          -paramA Δ ω l*paramB Δ ω l*f x) from h]
      ring


/-- A quantized reduced polynomial gives a genuine differentiable
radial solution on the global chart interior. Does not establish the
full self-adjoint domain or prove all eigenstates arise this way. -/
theorem global_radial_mode_exists {Δ ω : ℝ} {l N : ℕ}
    (hB : 0 < paramB Δ ω l) (hω : ω = Δ+l+2*N) :
    ∃ p : ℝ[X], p.coeff 0 = 1 ∧ p.coeff N ≠ 0 ∧
      (∀ j : ℕ, N < j → p.coeff j = 0) ∧
      ∀ x : ℝ, 0 < x → x < 1 →
        let r := fun y => prefactor Δ l y * p.eval y
        radialJet Δ ω l x (r x) (deriv r x) (deriv (deriv r) x) = 0 := by
  obtain ⟨p,h0,hN,htail,hODE⟩ := global_polynomial_exists hB hω
  refine ⟨p,h0,hN,htail,?_⟩
  intro x hx h1
  have hder : deriv (fun y => p.eval y) = fun y => p.derivative.eval y := by
    funext y; exact p.deriv
  have hd : Differentiable ℝ (deriv (fun y => p.eval y)) := by
    rw [hder]; exact p.derivative.differentiable
  dsimp only
  rw [radial_operator_factor Δ ω l hx h1 _ p.differentiable hd]
  rw [hder, p.derivative.deriv]
  have hh := congrArg (fun q : ℝ[X] => q.eval x) hODE
  simp only [hyperOp, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at hh
  rw [show x*(1-x)*p.derivative.derivative.eval x+
      (paramC l-(paramA Δ ω l+paramB Δ ω l+1)*x)*p.derivative.eval x
        -paramA Δ ω l*paramB Δ ω l*p.eval x = 0 by linarith [hh]]
  ring


/-- Standard global radial operator in ρ, obtained from the global
metric and angular eigenvalue. The coordinate change to x=sin²ρ is
verified with actual derivatives below. -/
def rhoOperator (Δ ω : ℝ) (l : ℕ) (r : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  deriv (deriv r) ρ + 2/(Real.sin ρ*Real.cos ρ)*deriv r ρ +
    (ω^2-(l:ℝ)*(l+1)/(Real.sin ρ)^2-Δ*(Δ-3)/(Real.cos ρ)^2)*r ρ

def radialX (ρ : ℝ) : ℝ := Real.sin ρ ^ 2

theorem radialX_deriv (ρ : ℝ) :
    HasDerivAt radialX (2*Real.sin ρ*Real.cos ρ) ρ := by
  convert (Real.hasDerivAt_sin ρ).pow 2 using 1
  <;> first | rfl | norm_num | ring

theorem radialX_second (ρ : ℝ) :
    HasDerivAt (deriv radialX) (2*(1-2*Real.sin ρ^2)) ρ := by
  have heq : deriv radialX = fun t => 2*Real.sin t*Real.cos t := by
    funext t; exact (radialX_deriv t).deriv
  rw [heq]
  have h := (((Real.hasDerivAt_sin ρ).const_mul 2).mul (Real.hasDerivAt_cos ρ))
  convert h using 1
  nlinarith [Real.sin_sq_add_cos_sq ρ]

theorem global_rho_to_x (Δ ω : ℝ) (l : ℕ) (ρ : ℝ)
    (hs : Real.sin ρ ≠ 0) (hc : Real.cos ρ ≠ 0)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hdf : Differentiable ℝ (deriv f)) :
    rhoOperator Δ ω l (fun t => f (radialX t)) ρ =
       radialJet Δ ω l (radialX ρ) (f (radialX ρ)) (deriv f (radialX ρ))
          (deriv (deriv f) (radialX ρ)) := by
  have hd : deriv (fun t => f (radialX t)) =
      fun t => deriv f (radialX t)*(2*Real.sin t*Real.cos t) := by
    funext t
    exact ((hf (radialX t)).hasDerivAt.comp t (radialX_deriv t)).deriv
  have ht : HasDerivAt (fun t => 2*Real.sin t*Real.cos t)
      (2*(1-2*Real.sin ρ^2)) ρ := by
    have heq : deriv radialX = fun t => 2*Real.sin t*Real.cos t := by
      funext t; exact (radialX_deriv t).deriv
    rw [← heq]
    exact radialX_second ρ
  have hd2 := (((hdf (radialX ρ)).hasDerivAt.comp ρ (radialX_deriv ρ)).mul ht).deriv
  unfold rhoOperator radialJet
  rw [hd]
  rw [show deriv (fun t => deriv f (radialX t)*(2*Real.sin t*Real.cos t)) ρ =
      (deriv (deriv f) (radialX ρ)*(2*Real.sin ρ*Real.cos ρ))*
        (2*Real.sin ρ*Real.cos ρ) + deriv f (radialX ρ)*(2*(1-2*Real.sin ρ^2)) from hd2]
  have hsin : Real.sin ρ^2 + Real.cos ρ^2 = 1 := Real.sin_sq_add_cos_sq ρ
  unfold radialX
  rw [show 1-Real.sin ρ^2 = Real.cos ρ^2 by linarith]
  field_simp
  ring

theorem global_rho_to_x_local (Δ ω : ℝ) (l : ℕ) (ρ : ℝ)
    (hs : Real.sin ρ ≠ 0) (hc : Real.cos ρ ≠ 0)
    (f : ℝ → ℝ) (hf : ∀ t ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ f t)
    (hdf : DifferentiableAt ℝ (deriv f) (radialX ρ)) :
    rhoOperator Δ ω l (fun t => f (radialX t)) ρ =
       radialJet Δ ω l (radialX ρ) (f (radialX ρ)) (deriv f (radialX ρ))
          (deriv (deriv f) (radialX ρ)) := by
  have hx : radialX ρ ∈ Set.Ioo (0:ℝ) 1 := by
    unfold radialX
    constructor
    · positivity
    · nlinarith [Real.sin_sq_add_cos_sq ρ, sq_pos_of_ne_zero hc]
  have hnear : ∀ᶠ t in 𝓝 ρ, radialX t ∈ Set.Ioo (0:ℝ) 1 :=
    (radialX_deriv ρ).continuousAt (IsOpen.mem_nhds isOpen_Ioo hx)
  have hd : deriv (fun t => f (radialX t)) =ᶠ[𝓝 ρ]
      fun t => deriv f (radialX t)*(2*Real.sin t*Real.cos t) := by
    filter_upwards [hnear] with t ht
    exact ((hf (radialX t) ht).hasDerivAt.comp t (radialX_deriv t)).deriv
  have ht : HasDerivAt (fun t => 2*Real.sin t*Real.cos t)
      (2*(1-2*Real.sin ρ^2)) ρ := by
    have heq : deriv radialX = fun t => 2*Real.sin t*Real.cos t := by
      funext t; exact (radialX_deriv t).deriv
    rw [← heq]
    exact radialX_second ρ
  have hd2 := ((hdf.hasDerivAt.comp ρ (radialX_deriv ρ)).mul ht).deriv
  unfold rhoOperator radialJet
  rw [hd.deriv_eq, hd.eq_of_nhds]
  rw [show deriv (fun t => deriv f (radialX t)*(2*Real.sin t*Real.cos t)) ρ =
      (deriv (deriv f) (radialX ρ)*(2*Real.sin ρ*Real.cos ρ))*
        (2*Real.sin ρ*Real.cos ρ) + deriv f (radialX ρ)*(2*(1-2*Real.sin ρ^2)) from hd2]
  have hsin : Real.sin ρ^2 + Real.cos ρ^2 = 1 := Real.sin_sq_add_cos_sq ρ
  unfold radialX
  rw [show 1-Real.sin ρ^2 = Real.cos ρ^2 by linarith]
  field_simp
  ring


/-- Quantized modes solve the radial equation in the original global
coordinate ρ on the open physical interval. -/
theorem global_mode_original_coordinate {Δ ω : ℝ} {l N : ℕ}
    (hB : 0 < paramB Δ ω l) (hω : ω = Δ+l+2*N) :
    ∃ p : ℝ[X], p.coeff 0 = 1 ∧ p.coeff N ≠ 0 ∧
      (∀ j : ℕ, N < j → p.coeff j = 0) ∧
      ∀ ρ : ℝ, Real.sin ρ ≠ 0 → Real.cos ρ ≠ 0 →
        rhoOperator Δ ω l (fun t => prefactor Δ l (radialX t) * p.eval (radialX t)) ρ = 0 := by
  obtain ⟨p,h0,hN,htail,hp⟩ := global_radial_mode_exists hB hω
  refine ⟨p,h0,hN,htail,?_⟩
  intro ρ hs hc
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
  change rhoOperator Δ ω l (fun t => f (radialX t)) ρ = 0
  rw [global_rho_to_x_local Δ ω l ρ hs hc f hf hf2]
  exact hp _ hx.1 hx.2


open MeasureTheory Set

/-- A real beta-type weight is integrable for both exponents > −1.
Reuses Mathlib's sharp endpoint rpow integrability. -/
private theorem betaWeight_left {a : ℝ} (ha : -1 < a) (b : ℝ) :
    IntervalIntegrable (fun x : ℝ => x^a*(1-x)^b) volume 0 (1/2) := by
  apply IntervalIntegrable.mul_continuousOn (intervalIntegral.intervalIntegrable_rpow' ha)
  apply continuousOn_of_forall_continuousAt
  intro x hx
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
  have hcx : ContinuousAt (fun y : ℝ => 1-y) x := continuous_const.continuousAt.sub continuous_id.continuousAt
  exact hcx.rpow_const (Or.inl (by linarith [hx.2]))

private theorem betaWeight_integrable {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun x : ℝ => x^a*(1-x)^b) volume 0 1 := by
  refine (betaWeight_left ha b).trans ?_
  rw [IntervalIntegrable.iff_comp_neg]
  convert ((betaWeight_left hb a).comp_add_right 1).symm using 1
  · ext x
    rw [mul_comm]
    congr 2 <;> ring
  · norm_num
  · simp

/-- The Klein–Gordon radial norm density in x=sin²ρ of the polynomial
mode, apart from a positive common constant. -/
def normWeight (Δ : ℝ) (l : ℕ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  x^((l:ℝ)+1/2)*(1-x)^(Δ-3/2)*(p.eval x)^2 / 2

theorem mode_radial_normalizable (Δ : ℝ) (l : ℕ) (p : ℝ[X])
    (hΔ : 1/2 < Δ) :
    IntervalIntegrable (normWeight Δ l p) volume 0 1 := by
  have ha : -1 < (l:ℝ)+1/2 := by
    have hl : 0 ≤ (l:ℝ) := by positivity
    linarith
  have hb : -1 < Δ-3/2 := by linarith
  have hp : ContinuousOn (fun x : ℝ => (p.eval x)^2) (uIcc (0:ℝ) 1) :=
    (p.differentiable.continuous.pow 2).continuousOn
  exact ((betaWeight_integrable ha hb).mul_continuousOn hp).div_const 2


/-- Algebraically derives the KG norm density after the actual
 x=sin²ρ change of variables from tan²ρ |r|²dρ. -/
theorem normWeight_from_jacobian (Δ : ℝ) (l : ℕ) (p : ℝ[X]) {x : ℝ}
    (hx : 0 < x) (h1 : x < 1) :
    normWeight Δ l p x =
      (x/(1-x)) * (prefactor Δ l x * p.eval x)^2 /
        (2*x^(1/2:ℝ)*(1-x)^(1/2:ℝ)) := by
  have hy : 0 < 1-x := by linarith
  unfold normWeight prefactor
  have hxl : x^((l:ℝ)+1/2) = x^(l:ℝ)*x^(1/2:ℝ) := Real.rpow_add hx _ _
  have hyΔ : (1-x)^(Δ-3/2) = (1-x)^Δ/(1-x)^(3/2:ℝ) := Real.rpow_sub hy _ _
  have hxp : (x^((l:ℝ)/2))^2 = x^(l:ℝ) := by
    rw [pow_two, ← Real.rpow_add hx]
    congr 1
    ring
  have hyp : ((1-x)^(Δ/2))^2 = (1-x)^Δ := by
    rw [pow_two, ← Real.rpow_add hy]
    congr 1
    ring
  have hy32 : (1-x)^(3/2:ℝ) = (1-x)*(1-x)^(1/2:ℝ) := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add hy, Real.rpow_one]
  have hx12 : x^(1/2:ℝ)*x^(1/2:ℝ) = x := by
    rw [← Real.rpow_add hx]
    norm_num
  rw [hxl,hyΔ,hy32,mul_pow,mul_pow,hxp,hyp]
  have hxhalf : x^(1/2:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hyhalf : (1-x)^(1/2:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  field_simp
  nlinarith [hx12]

end
end AdS4CFT3.GlobalSpectrum
#print axioms AdS4CFT3.GlobalSpectrum.exact_global_frequency

#print axioms AdS4CFT3.GlobalSpectrum.global_frequency_iff_termination
#print axioms AdS4CFT3.GlobalSpectrum.normalized_solution_unique

#print axioms AdS4CFT3.GlobalSpectrum.hyperOp_zero_iff

#print axioms AdS4CFT3.GlobalSpectrum.global_polynomial_exists

#print axioms AdS4CFT3.GlobalSpectrum.global_polynomial_iff

#print axioms AdS4CFT3.GlobalSpectrum.radial_hypergeometric_conjugacy

#print axioms AdS4CFT3.GlobalSpectrum.prefactor_second

#print axioms AdS4CFT3.GlobalSpectrum.radial_operator_factor

#print axioms AdS4CFT3.GlobalSpectrum.global_radial_mode_exists

#print axioms AdS4CFT3.GlobalSpectrum.global_rho_to_x

#print axioms AdS4CFT3.GlobalSpectrum.global_rho_to_x_local

#print axioms AdS4CFT3.GlobalSpectrum.global_mode_original_coordinate

#print axioms AdS4CFT3.GlobalSpectrum.mode_radial_normalizable

#print axioms AdS4CFT3.GlobalSpectrum.normWeight_from_jacobian
