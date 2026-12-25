import AdS4CFT3.D4FluxThreeFormVectorMaxwell
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A cone-Hodge derivation of the spin-one tower, not a fitted mass

Write the flat eight-dimensional cone metric as dr²+r² g₇. A homogeneous
ambient harmonic 2-form with degree-n coefficient polynomials has Lie
weight a=n+2; if tangential it is r^aY with no radial component. The
two polar Hodge formulas are
⋆(dr∧β_q)=r^(7−2q)⋆₇β and
⋆(β_q)=(-1)^q r^(7−2q) dr∧⋆₇β.
Explicitly differentiate the TWO radial powers in ⋆d(r^aY).
The angular eigenvalue (n+2)(n+4), four-dimensional Proca mass and
unitary boundary dimension follow from this calculation. We do not prove
a general completeness theorem for expansion of arbitrary L² 2-forms.
A nonzero tangential homogeneous ambient polynomial representative is
assumed; the n=1 constant-three-form construction is treated separately.
See Ikeda–Taniguchi, Osaka J. Math. 15 (1978) 515–546, and
Bianchi–Poghossian–Samsonyan, arXiv:1005.5307, Table 1. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoFormConeHarmonics
open D4FluxThreeFormVectorMaxwell
variable {I:ℕ→Type*} [∀p,AddCommGroup (I p)] [∀p,Module ℝ (I p)]
variable {H:ℕ→Type*} [∀p,AddCommGroup (H p)] [∀p,Module ℝ (H p)]
def radial (n:ℕ) (r:ℝ):ℝ:=r^(n+2)
def radial' (n:ℕ) (r:ℝ):ℝ:=((n:ℝ)+2)*r^(n+1)
theorem radial_d (n:ℕ) (r:ℝ):HasDerivAt (radial n) (radial' n r) r:=by
  change HasDerivAt (fun x:ℝ=>x^(n+2)) (((n:ℝ)+2)*r^(n+1)) r
  convert hasDerivAt_pow (n+2) r using 1 <;>simp
/-- ⋆d(r^aY) has tangential coefficient r³∂ᵣr^a and radial
coefficient −r⋅r^a: a 2-form and a 3-form scale differently. -/
def tangential (n:ℕ) (r:ℝ):ℝ:=r^3*radial' n r
def normal (n:ℕ) (r:ℝ):ℝ:= -r*radial n r
def eigenvalue (n:ℕ):ℝ:=((n:ℝ)+2)*(n+4)
theorem scale_t (n:ℕ) (r:ℝ):tangential n r=((n:ℝ)+2)*r^(n+4):=by
  unfold tangential radial';simp only [pow_succ];ring
theorem scale_n (n:ℕ) (r:ℝ):normal n r= -r^(n+3):=by
  unfold normal radial;simp only [pow_succ];ring
theorem star_d (n:ℕ) (r:ℝ):HasDerivAt (tangential n) (eigenvalue n*r^(n+3)) r:=by
  convert ((hasDerivAt_pow (n+4) r).const_mul ((n:ℝ)+2)) using 1
  · funext t;exact scale_t n t
  · simp [eigenvalue];ring
/-- These are the actual polar components of d⋆d(r^aY): the minus sign
in the second component is d(dr∧γ)=−dr∧dγ; normal already has the
independent product-star sign. -/
def coneMaxwell (K:Seven I) (n:ℕ) (y:I 2) (r:ℝ):I 6×I 5:=
  (tangential n r • K.d 5 (K.star₂ y),
    (deriv (tangential n) r) • K.star₂ y - normal n r • K.d 4 (K.star₃ (K.d 2 y)))
theorem radial_split (K:Seven I) (n:ℕ) (y:I 2) (r:ℝ):
    coneMaxwell K n y r=((((n:ℝ)+2)*r^(n+4)) • K.d 5 (K.star₂ y),
      (r^(n+3)) • (eigenvalue n • K.star₂ y+K.d 4 (K.star₃ (K.d 2 y)))) := by
  simp only [coneMaxwell,scale_t,scale_n,(star_d n r).deriv,neg_smul,sub_neg_eq_add,
    smul_add,smul_smul,mul_comm]
theorem cone_iff (K:Seven I) (n:ℕ) (y:I 2):
    (∀r:ℝ,0<r→coneMaxwell K n y r=0) ↔Coclosed K y ∧angular K y=eigenvalue n • y := by
  rw [star_eigen]
  constructor
  · intro h;have f:=h 1 zero_lt_one;rw [radial_split] at f
    simp only [one_pow,mul_one,one_smul,Prod.mk_eq_zero] at f
    have E: (n:ℝ)+2≠0:=by positivity
    refine ⟨(smul_eq_zero.mp f.1).resolve_left E,?_⟩
    rw [neg_smul];exact eq_neg_of_add_eq_zero_right f.2
  · rintro ⟨c,e⟩ r _
    change K.d 5 (K.star₂ y)=0 at c
    rw [radial_split,c,e,neg_smul];simp
def mass (n:ℕ):ℝ:=eigenvalue n/4
theorem ads_radius (L:ℝ) (L₀:0<L) (n:ℕ):eigenvalue n/(2*L)^2=mass n/L^2:=by
  unfold mass;field_simp [L₀.ne'] <;>ring
theorem positive (n:ℕ):0<eigenvalue n:=by unfold eigenvalue;positivity
theorem not_longitudinal (K:Seven I) (n:ℕ) (y:I 2) (Y:y≠0)
    (F:∀r:ℝ,0<r→coneMaxwell K n y r=0):K.d 2 y≠0 ∧y∉LinearMap.range (K.d 1):=by
  have e:=((cone_iff _ _ _).mp F).2
  exact ⟨derivative_ne K _ _ Y (positive n).ne' e,not_exact K _ _ Y (positive n).ne' e⟩
theorem unitary (n:ℕ) (Δ:ℝ) (U:2≤Δ):
    (Δ-1)*(Δ-2)=mass n ↔Δ=3+(n:ℝ)/2 := by
  have N:0≤(n:ℝ):=by positivity
  constructor
  · intro e
    have h:(Δ-(3+(n:ℝ)/2))*(Δ+(n:ℝ)/2)=0:=by unfold mass eigenvalue at e;linear_combination e
    rcases mul_eq_zero.mp h with a|b <;>linarith
  · rintro rfl;unfold mass eigenvalue;ring
/-- Angular eigenvalue is *derived* from the cone equation. Only the
standard polar Hodge formula and harmonic homogeneous ambient extension
enter; no sphere eigenvalue or KK-table energy appears as a premise. -/
theorem physical_mode (D:Four H) (K:Seven I) (L:ℝ) (L₀:0<L) (n:ℕ)
    (B:H 1) (y:I 2) (Y:y≠0) (F:∀r:ℝ,0<r→coneMaxwell K n y r=0):
    residual D K (2*L) B y=0 ↔ kinetic D B+(mass n/L^2) • D.star₁ B=0 := by
  obtain ⟨c,e⟩:=(cone_iff K n y).mp F
  rw [original_iff_Proca D K (2*L) (eigenvalue n) (by positivity) (positive n).ne' B y Y c e,
    proca,ads_radius L L₀ n]
end AdS4CFT3.D4FluxTwoFormConeHarmonics
#print axioms AdS4CFT3.D4FluxTwoFormConeHarmonics.physical_mode
