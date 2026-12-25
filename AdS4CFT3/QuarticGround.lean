import AdS4CFT3.PhysicalGram
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Global AdS₄ quartic contact matrix element for the first double trace
Conventions: unit AdS radius, canonical real scalar, +λ:φ⁴:/4! in H.
The true KG slice factor tan²ρ and the interaction volume sin²ρ/cos⁴ρ
are different. Standard and alternate scalar quantizations are both covered.
Physics reference: Fitzpatrick–Katz–Poland–Simmons-Duffin, arXiv:1007.2412.
The result is formal verification of a known tree-level observable, not a
nonperturbative construction of the interacting Hamiltonian or ABJM. -/
namespace AdS4CFT3.QuarticGround
open JacobiNorm BallJacobi BallEquation GlobalSpectrum FullGram PhysicalGram
open Polynomial Set MeasureTheory Real
open scoped BigOperators
noncomputable section

/-- Ordinary geometric S² area, not the angular probability measure. -/
def sphereArea : ℝ := ∫ _φ in (0:ℝ)..2*π,∫ θ in (0:ℝ)..π,sin θ

theorem sphere_area : sphereArea=4*π := by
  simp [sphereArea,integral_sin];ring

def ground (Δ ρ : ℝ) := (cos ρ)^Δ
def beta (v : ℝ) := Gamma (3/2)*Gamma (v-1/2)/Gamma (v+1)
def slice (Δ : ℝ) := ∫ ρ in (0:ℝ)..π/2,(sin ρ)^2/(cos ρ)^2*(ground Δ ρ)^2
def contact (Δ : ℝ) := ∫ ρ in (0:ℝ)..π/2,(sin ρ)^2/(cos ρ)^4*(ground Δ ρ)^4

theorem zero_poly (v : ℝ) : hyperPoly v 0 0=1 := by simp [hyperPoly,truncPoly,coeff_zero]

theorem radial_ground (v ρ : ℝ) : radial v 0 0 ρ=ground v ρ := by simp [radial,ground,zero_poly]

theorem slice_beta {v : ℝ} (hv : 1/2<v) : slice v=beta v/2 := by
  have h:=rho_integral v 0 0 0 0
  have hJ : (∫ x in (0:ℝ)..1,crossPoly v 0 0 0 0 x)=JNorm v 0 0 := by
    unfold crossPoly crossWeight JNorm RadialOrthogonality.weight
    simp [zero_poly]
  rw [hJ,norm_zero hv] at h
  simp only [rhoIntegrand,radial_ground] at h
  unfold slice beta;rw [show (fun ρ=>(sin ρ)^2/(cos ρ)^2*ground v ρ^2)=
    (fun ρ=>(sin ρ)^2/(cos ρ)^2*ground v ρ*ground v ρ) by funext ρ;ring,h]
  unfold α β;norm_num;ring_nf

/-- The quartic radial overlap is the independently verified KG ground integral
with shifted effective weight. The contact-integrability threshold here is Δ>3/4. -/
theorem contact_slice (v : ℝ) : contact v=slice (2*v-1) := by
  unfold contact slice;apply intervalIntegral.integral_congr_uIoo;intro ρ hρ
  have hp : 0<π/2 := by positivity
  rw [uIoo_of_lt hp] at hρ
  have hc : 0<cos ρ := cos_pos_of_mem_Ioo ⟨by linarith [hρ.1],hρ.2⟩
  unfold ground;dsimp only
  rw [rpow_sub_one hc.ne',show 2*v=v*2 by ring,rpow_mul hc.le,rpow_two]
  field_simp [hc.ne'] <;> ring

theorem contact_beta {v : ℝ} (hv : 3/4<v) : contact v=beta (2*v-1)/2 := by
  rw [contact_slice,slice_beta (by linarith)]

theorem beta_pos {v : ℝ} (hv : 1/2<v) : 0<beta v := by
  unfold beta
  exact div_pos (mul_pos (Gamma_pos_of_pos (by norm_num)) (Gamma_pos_of_pos (by linarith))) (Gamma_pos_of_pos (by linarith))

/-- Squared coefficient of the unit-current mode N cos(ρ)^Δ. -/
def normSq (v : ℝ) := 1/(sphereArea*(2*v)*slice v)
def mode (v ρ : ℝ) := sqrt (normSq v)*ground v ρ

theorem norm_sq {v : ℝ} (hv : 1/2<v) : normSq v=1/(4*π*v*beta v) := by
  rw [normSq,sphere_area,slice_beta hv];ring

theorem norm_pos {v : ℝ} (hv : 1/2<v) : 0<normSq v := by
  rw [norm_sq hv]
  have hβ:=beta_pos hv
  have hz : 0<v := by linarith
  positivity

theorem unit_KG {v : ℝ} (hv : 1/2<v) :
    sphereArea*(2*v)*(∫ ρ in (0:ℝ)..π/2,(sin ρ)^2/(cos ρ)^2*(mode v ρ)^2)=1 := by
  have he (ρ : ℝ) : (sin ρ)^2/(cos ρ)^2*mode v ρ^2=normSq v*((sin ρ)^2/(cos ρ)^2*ground v ρ^2) := by
    rw [mode,mul_pow,sq_sqrt (norm_pos hv).le];ring
  simp_rw [he];rw [intervalIntegral.integral_const_mul];change sphereArea*(2*v)*(normSq v*slice v)=1
  rw [norm_sq hv,sphere_area,slice_beta hv];field_simp [(beta_pos hv).ne',pi_pos.ne',show v≠0 by linarith] <;>ring

/-- Polynomial oscillator representation a†=X, a=d/dX. In a normalized
number-state diagonal matrix element the bra/ket sqrt(m!) factors cancel. -/
def normal4 (u : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  C (u^4)*(∑ k∈Finset.range 5,C ((4:ℕ).choose k:ℝ)*X^(4-k)*((Polynomial.derivative^[k]) p))
def bose (m : ℕ) (u : ℝ) := (normal4 u (X^m)).coeff m

theorem bose_two (u : ℝ) : bose 2 u=12*u^4 := by
  have hh : (∑ k∈Finset.range 5,C ((4:ℕ).choose k:ℝ)*X^(4-k)*((Polynomial.derivative^[k]) ((X:Polynomial ℝ)^2)))=
      X^6+C 8*X^4+C 12*X^2 := by
    norm_num [Finset.sum_range_succ,Nat.choose,Function.iterate_succ_apply,Polynomial.derivative_pow,Polynomial.derivative_mul,Polynomial.C_ofNat] <;> ring
  rw [bose,normal4,hh,coeff_C_mul]
  norm_num [coeff_add,coeff_C_mul,coeff_X_pow] <;>ring

/-- Diagonal physical contact Hamiltonian, including the Bose factor,
proper volume on a time slice times the lapse, and the 4! denominator. -/
def matrix (v g : ℝ) := g/24*sphereArea*(∫ ρ in (0:ℝ)..π/2,(sin ρ)^2/(cos ρ)^4*bose 2 (mode v ρ))

theorem matrix_radial {v : ℝ} (hv : 1/2<v) (g : ℝ) :
    matrix v g=g/2*sphereArea*normSq v^2*contact v := by
  have he (ρ : ℝ) : (sin ρ)^2/(cos ρ)^4*bose 2 (mode v ρ)=(12*normSq v^2)*((sin ρ)^2/(cos ρ)^4*ground v ρ^4) := by
    rw [bose_two,mode,mul_pow,show sqrt (normSq v)^4=(sqrt (normSq v)^2)^2 by ring,sq_sqrt (norm_pos hv).le];ring
  unfold matrix;simp_rw [he];rw [intervalIntegral.integral_const_mul];unfold contact;ring

/-- First-order connected two-particle energy matrix element for arbitrary admissible Δ. -/
theorem matrix_beta {v : ℝ} (hv : 3/4<v) (g : ℝ) :
    matrix v g=g*π*beta (2*v-1)/(4*π*v*beta v)^2 := by
  rw [matrix_radial (by linarith) g,norm_sq (by linarith),sphere_area,contact_beta hv];ring

theorem half_gamma : Gamma (3/2)=sqrt π/2 := by
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num : (1/2:ℝ)≠0),Gamma_one_half_eq];ring

theorem beta_one : beta 1=π/2 := by
  unfold beta;rw [show (1:ℝ)-1/2=1/2 by norm_num,half_gamma,Gamma_one_half_eq,Gamma_add_one one_ne_zero,Gamma_one];field_simp; nlinarith [Real.sq_sqrt pi_pos.le]

theorem beta_two : beta 2=π/8 := by
  unfold beta;rw [show (2:ℝ)-1/2=3/2 by norm_num,half_gamma,Gamma_add_one (by norm_num : (2:ℝ)≠0),
    show (2:ℝ)=1+1 by norm_num,Gamma_add_one one_ne_zero,Gamma_one];field_simp;nlinarith [Real.sq_sqrt pi_pos.le]

theorem beta_three : beta 3=π/16 := by
  unfold beta;rw [show (3:ℝ)-1/2=3/2+1 by norm_num,Gamma_add_one (by norm_num : (3/2:ℝ)≠0),half_gamma,
    Gamma_add_one (by norm_num : (3:ℝ)≠0),show (3:ℝ)=2+1 by norm_num,Gamma_add_one (by norm_num : (2:ℝ)≠0),
    show (2:ℝ)=1+1 by norm_num,Gamma_add_one one_ne_zero,Gamma_one];field_simp;nlinarith [Real.sq_sqrt pi_pos.le]

/-- Same m²=−2, two distinct boundary quantizations. -/
theorem quantizations (g : ℝ) : matrix 2 g=g/(16*π^2) ∧ matrix 1 g=g/(8*π^2) := by
  constructor
  · rw [matrix_beta (by norm_num : (3/4:ℝ)<2),show 2*(2:ℝ)-1=3 by norm_num,beta_three,beta_two]
    field_simp [pi_pos.ne'] <;> ring
  · rw [matrix_beta (by norm_num : (3/4:ℝ)<1),show 2*(1:ℝ)-1=1 by norm_num,beta_one]
    field_simp [pi_pos.ne'] <;> ring

#print axioms quantizations
end
end AdS4CFT3.QuarticGround
