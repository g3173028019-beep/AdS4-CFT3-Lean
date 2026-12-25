import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Single-brane zero-angular-momentum oscillator in the half-BPS monopole sector

Sheikh-Jabbari–Simón, arXiv:0904.4605, eqs. (3.6)–(3.8), reduce the
single-polarization protected path integral, assuming closure of that
sector, to radial two-dimensional oscillators. In their rescaled positive
radius r the differential operator is −∂ᵣ²−r⁻¹∂ᵣ+r². Construct *actual*
eigenfunctions exp(−r²/2)Lₙ(r²) and prove this differential equation,
including the regular, nonzero behavior at r=0. The level k converts
dimensionless excitation gaps into the ABJM energy; the centrifugal term
is zero, distinguishing these modes from holomorphic 2d oscillators. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSRadialLaguerre
open Polynomial (C X)
abbrev P:=Polynomial ℝ
def coeff (n j:ℕ):ℝ:=(-1:ℝ)^j*n.choose j/j.factorial
def poly (n:ℕ):P:=∑i∈Finset.range (n+1),C (coeff n i)*X^i
theorem cutoff (n j:ℕ) (H:n<j):coeff n j=0:=by simp [coeff,Nat.choose_eq_zero_of_lt H]
theorem coefficients (n j:ℕ):(poly n).coeff j=coeff n j := by
  simp only [poly,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  by_cases h:j≤n
  · rw [Finset.sum_eq_single j];simp
    · intro i _ I;simp [Ne.symm I]
    · intro N;exact False.elim (N (Finset.mem_range.mpr (by omega)))
  · rw [cutoff n j (by omega)];apply Finset.sum_eq_zero;intro i I
    have G:=Finset.mem_range.mp I;rw [if_neg (by omega)]
theorem next (n j:ℕ):((j:ℝ)+1)^2*coeff n (j+1)=((j:ℝ)-n)*coeff n j := by
  by_cases h:j≤n
  · have F:(j.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
    have J:(j:ℝ)+1≠0:=by positivity
    have V:=congrArg (fun a:ℕ=>(a:ℝ)) (Nat.choose_succ_right_eq n j)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] at V
    calc
      _= -((-1:ℝ)^j)/(j.factorial:ℝ)*((n.choose (j+1):ℝ)*((j:ℝ)+1)):=by
        simp only [coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ];field_simp [F,J] <;>ring
      _=_:=by rw [V];unfold coeff;ring
  · rw [cutoff n j (by omega),cutoff n (j+1) (by omega)];ring
theorem at_origin (n:ℕ):(poly n).eval 0=1 := by
  rw [←Polynomial.coeff_zero_eq_eval_zero,coefficients];simp [coeff]
theorem top (n:ℕ):(poly n).coeff n=(-1:ℝ)^n/n.factorial := by rw [coefficients];simp [coeff]
theorem nonzero (n:ℕ):poly n≠0 := by
  intro z;have h:=at_origin n;rw [z,Polynomial.eval_zero] at h;norm_num at h
def residue (n:ℕ) (p:P):P:=X*p.derivative.derivative+p.derivative-X*p.derivative+C (n:ℝ)*p
theorem residue_coeff (n j:ℕ) (p:P):
    (residue n p).coeff j=((j:ℝ)+1)^2*p.coeff (j+1)+((n:ℝ)-j)*p.coeff j := by
  cases j with
  | zero=>simp [residue,Polynomial.coeff_derivative] <;>ring
  | succ j=>simp only [residue,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul,Polynomial.coeff_derivative,Nat.cast_succ];ring
theorem ode (n:ℕ):residue n (poly n)=0 := by
  ext j;rw [residue_coeff,coefficients,coefficients,next];simp <;>ring
theorem pointwise (n:ℕ) (x:ℝ):
    x*(poly n).derivative.derivative.eval x+(1-x)*(poly n).derivative.eval x+n*(poly n).eval x=0 := by
  have E:=congrArg (Polynomial.eval x) (ode n)
  simp only [residue,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_zero] at E
  linear_combination E
def gaussian (x:ℝ):ℝ:=Real.exp (-x/2)
def shape (p:P) (x:ℝ):ℝ:=gaussian x*p.eval x
def slope (p:P) (x:ℝ):ℝ:=gaussian x*(p.derivative.eval x-p.eval x/2)
def curvature (p:P) (x:ℝ):ℝ:=gaussian x*(p.derivative.derivative.eval x-p.derivative.eval x+p.eval x/4)
theorem gaussian_deriv (x:ℝ):HasDerivAt gaussian (-gaussian x/2) x := by
  convert (((hasDerivAt_id' x).neg.div_const 2).exp) using 1
  · funext t;rfl
  · unfold gaussian;simp;ring
theorem shape_deriv (p:P) (x:ℝ):HasDerivAt (shape p) (slope p x) x := by
  convert (gaussian_deriv x).mul (p.hasDerivAt x) using 1
  · funext t;rfl
  · unfold slope;ring
theorem slope_deriv (p:P) (x:ℝ):HasDerivAt (slope p) (curvature p x) x := by
  convert (gaussian_deriv x).mul ((p.derivative.hasDerivAt x).sub ((p.hasDerivAt x).div_const 2)) using 1
  · funext t;rfl
  · unfold curvature; dsimp;ring
def wave (n:ℕ) (r:ℝ):ℝ:=shape (poly n) (r^2)
def velocity (n:ℕ) (r:ℝ):ℝ:=2*r*slope (poly n) (r^2)
def acceleration (n:ℕ) (r:ℝ):ℝ:=2*slope (poly n) (r^2)+4*r^2*curvature (poly n) (r^2)
theorem square (r:ℝ):HasDerivAt (fun t:ℝ=>t^2) (2*r) r:=by
  convert (hasDerivAt_id' r).pow 2 using 1 <;>first |rfl |(simp <;>ring)
theorem first (n:ℕ) (r:ℝ):HasDerivAt (wave n) (velocity n r) r:=by
  convert (shape_deriv (poly n) (r^2)).comp r (square r) using 1
  · funext t;rfl
  · unfold velocity;ring
theorem second (n:ℕ) (r:ℝ):HasDerivAt (velocity n) (acceleration n r) r:=by
  convert ((hasDerivAt_id r).const_mul 2).mul ((slope_deriv (poly n) (r^2)).comp r (square r)) using 1
  · funext t;rfl
  · unfold acceleration;simp <;>ring
def radialHamiltonian (f:ℝ→ℝ) (r:ℝ):ℝ:= -deriv (deriv f) r-(1/r)*deriv f r+r^2*f r
theorem eigenmode (n:ℕ) (r:ℝ) (H:0<r):radialHamiltonian (wave n) r=(4*n+2)*wave n r := by
  have F:deriv (wave n)=velocity n:=funext (fun t=>(first n t).deriv)
  rw [radialHamiltonian,F,(second n r).deriv]
  have C:(1/r)*(2*r*slope (poly n) (r^2))=2*slope (poly n) (r^2):=by field_simp [H.ne']
  rw [velocity,C];unfold acceleration wave shape slope curvature
  have L:=pointwise n (r^2)
  linear_combination (-4*gaussian (r^2))*L
theorem regular (n:ℕ):wave n 0=1 ∧deriv (wave n) 0=0 := by
  rw [(first n 0).deriv];simp [wave,shape,gaussian,at_origin,velocity]
end AdS4CFT3.D4FluxHalfBPSRadialLaguerre
#print axioms AdS4CFT3.D4FluxHalfBPSRadialLaguerre.eigenmode
