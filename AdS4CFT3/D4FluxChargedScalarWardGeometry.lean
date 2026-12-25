import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Euclidean position-space current tensor for charged ABJM scalar KK primaries

The equal-dimension scalar pair and a conserved dimension-two current have
one parity-even separated tensor in d=3 (standard conformal covariance).
We work with its actual vector field in ordinary three-dimensional Cartesian
coordinates, with sources at y=0 and z=−R e₃. The angular derivative variables
are u=cos θ and φ. The oriented area element has density r² in these variables.
Its radial contraction vanishes in no approximation: it is a rational function
of the distance to the second source. Overall CFT normalization is fixed by
the integrated Ward identity in the companion file, not assumed here. -/
noncomputable section
namespace AdS4CFT3.D4FluxChargedScalarWardGeometry
abbrev V:=Fin 3→ℝ
def dot (x y:V):ℝ:=∑i,x i*y i
def radius (x:V):ℝ:=Real.sqrt (dot x x)
def axis:V:=![0,0,1]
def unit (u φ:ℝ):V:=![Real.sqrt (1-u^2)*Real.cos φ,Real.sqrt (1-u^2)*Real.sin φ,u]
def rel (R r u φ:ℝ):V:=fun i=>r*unit u φ i+R*axis i
def pos (r u φ:ℝ):V:=fun i=>r*unit u φ i
def sq (R r u:ℝ):ℝ:=R^2+2*r*R*u+r^2
def current (v w:V):V:=fun i=>(v i/radius v^2-w i/radius w^2)/(radius v*radius w)
theorem normalized {u:ℝ} (U:|u|≤1) (φ:ℝ):dot (unit u φ) (unit u φ)=1 := by
  have u2:u^2≤1:=by nlinarith [sq_abs u,abs_nonneg u,mul_self_le_mul_self (abs_nonneg u) U]
  have S:=Real.sq_sqrt (sub_nonneg.mpr u2)
  simp [dot,unit,Fin.sum_univ_succ,Matrix.cons_val_succ];nlinarith [Real.sin_sq_add_cos_sq φ,
    congrArg (fun a:ℝ=>Real.sqrt (1-u^2)^2*a) (Real.sin_sq_add_cos_sq φ)]
theorem along (x:V):dot x axis=x 2:=by simp [dot,axis,Fin.sum_univ_succ,Matrix.cons_val_succ]
theorem axis_unit:dot axis axis=1:=by rw [along];rfl
theorem linear₂ (x y z:V) (a b:ℝ):
    dot x (fun i=>a*y i+b*z i)=a*dot x y+b*dot x z := by
  simp only [dot,Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;ring
theorem linear₁ (x y z:V) (a b:ℝ):
    dot (fun i=>a*x i+b*y i) z=a*dot x z+b*dot y z := by
  simp only [dot,Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;ring
theorem toward (R r u φ:ℝ) (U:|u|≤1):dot (unit u φ) (rel R r u φ)=r+R*u:=by
  change dot (unit u φ) (fun i=>r*unit u φ i+R*axis i)=r+R*u
  rw [linear₂,normalized U,along];simp [unit,Matrix.cons_val_succ]
theorem first_radius (r:ℝ) (P:0≤r) (u φ:ℝ) (U:|u|≤1):radius (pos r u φ)=r:=by
  have E:dot (pos r u φ) (pos r u φ)=r^2*dot (unit u φ) (unit u φ):=by
    simp only [dot,pos,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
  rw [radius,E,normalized U,mul_one,Real.sqrt_sq P]
theorem second_radius (R r u φ:ℝ) (U:|u|≤1):radius (rel R r u φ)=Real.sqrt (sq R r u):=by
  have z:dot axis (rel R r u φ)=r*u+R:=by
    change dot axis (fun i=>r*unit u φ i+R*axis i)=r*u+R
    rw [linear₂,axis_unit];simp [dot,axis,unit,Fin.sum_univ_succ,Matrix.cons_val_succ]
  unfold radius;congr 1
  calc
    dot (rel R r u φ) (rel R r u φ)=r*dot (unit u φ) (rel R r u φ)+R*dot axis (rel R r u φ):=linear₁ _ _ _ _ _
    _=sq R r u:=by rw [toward _ _ _ _ U,z];unfold sq;ring
theorem separated (R r:ℝ) (H:0<R) (P:0<r) (N:r≠R) (u:ℝ) (U:-1≤u):0<sq R r u := by
  have a:0<(R-r)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr N.symm)
  have b:0≤2*r*R*(u+1):=mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.le) H.le) (by linarith)
  unfold sq;nlinarith
def surfaceFlux (R r u:ℝ):ℝ:=(R^2+r*R*u)/(Real.sqrt (sq R r u))^3
theorem radial (R r:ℝ) (H:0<R) (P:0<r) (N:r≠R) (u φ:ℝ) (U:|u|≤1):
    r^2*dot (unit u φ) (current (pos r u φ) (rel R r u φ))=surfaceFlux R r u := by
  let s:=Real.sqrt (sq R r u)
  have S:0<sq R r u:=separated R r H P N u (abs_le.mp U).1
  have S0:s≠0:=(Real.sqrt_pos.mpr S).ne';have S2:s^2=sq R r u:=Real.sq_sqrt S.le
  have E (i:Fin 3):current (pos r u φ) (rel R r u φ) i=
      (1/(r^3*s))*pos r u φ i+(-1/(r*s^3))*rel R r u φ i:=by
    rw [current,first_radius r P.le u φ U,second_radius R r u φ U];change (_/r^2-_/s^2)/(r*s)=_;field_simp;ring
  have dotp:dot (unit u φ) (pos r u φ)=r:=by
    have e:dot (unit u φ) (pos r u φ)=r*dot (unit u φ) (unit u φ):=by
      simp only [dot,pos,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    rw [e,normalized U,mul_one]
  rw [show current (pos r u φ) (rel R r u φ)=_ from funext E,linear₂,dotp,toward _ _ _ _ U]
  change _=(R^2+r*R*u)/s^3
  field_simp;dsimp [sq] at S2;linear_combination S2
/-- The vector changes sign on swapping the two scalar operators. -/
theorem exchange (x y:V):current y x= -current x y:=by funext i;simp only [current,Pi.neg_apply];ring
end AdS4CFT3.D4FluxChargedScalarWardGeometry
#print axioms AdS4CFT3.D4FluxChargedScalarWardGeometry.radial
