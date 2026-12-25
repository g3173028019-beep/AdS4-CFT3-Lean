import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! # The biunitary Vandermonde is harmonic for the sum of radial Laplacians

The gauge-fixed half-BPS measure contains D², with D=∏(rⱼ²−rᵢ²).
Conjugating its Laplacian by D could leave a state-dependent or constant
extra potential. Here we show the dangerous term ∑ᵢ(∂ᵢ²+rᵢ⁻¹∂ᵢ)D
vanishes identically. Differentiate the actual cofactor expansion of the
squared-radius Vandermonde determinant: in two radial dimensions the
monomial r^(2n) lowers one occupied row with coefficient 4n². For n>0
the decreased degree is another filled row, so its cofactor contraction
vanishes by A adj(A)=det(A) 1; n=0 has zero coefficient. No inverse
matrix is used, hence the cancellation also holds at positive collisions.
Only the later *conjugation by* D requires a regular chart. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSAlternantLaplacian
open Matrix
abbrev V (N:ℕ):=Fin N→ℝ
def basis (n:ℕ) (r:ℝ):ℝ:=r^(2*n)
def firstBasis (n:ℕ) (r:ℝ):ℝ:=(2*n:ℕ)*r^(2*n-1)
def secondBasis (n:ℕ) (r:ℝ):ℝ:=(2*n:ℕ)*((2*n-1:ℕ)*r^(2*n-1-1))
theorem basis_d (n:ℕ) (r:ℝ):HasDerivAt (basis n) (firstBasis n r) r:=hasDerivAt_pow _ _
theorem basis_dd (n:ℕ) (r:ℝ):HasDerivAt (firstBasis n) (secondBasis n r) r:=
  (hasDerivAt_pow (2*n-1) r).const_mul ((2*n:ℕ):ℝ)
theorem lowers (n:ℕ) (r:ℝ) (R:r≠0):
    secondBasis n r+firstBasis n r/r=4*(n:ℝ)^2*basis (n-1) r := by
  cases n with
  | zero=>simp [secondBasis,firstBasis,basis]
  | succ n=>
    have h:2*(n+1)-1=2*n+1:=by omega
    have g:2*n+1-1=2*n:=by omega
    simp only [secondBasis,firstBasis,basis,h,g,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
    field_simp [R];ring
def A {N:ℕ} (r:V N):Matrix (Fin N) (Fin N) ℝ:=fun m i=>basis m.val (r i)
def D {N:ℕ} (r:V N):ℝ:=(A r).det
theorem alternant {N:ℕ} (r:V N):D r=∏i:Fin N,∏j∈Finset.Ioi i,((r j)^2-(r i)^2) := by
  have E:A r=(Matrix.vandermonde fun j=>(r j)^2)ᵀ:=by ext m i;simp [A,basis,Matrix.vandermonde_apply,pow_mul]
  rw [D,E,Matrix.det_transpose,Matrix.det_vandermonde]
theorem change_column {N:ℕ} (r:V N) (i:Fin N) (t:ℝ):
    A (Function.update r i t)=(A r).updateCol i (fun m=>basis m.val t) := by
  ext m j;by_cases h:j=i <;>simp [A,Matrix.updateCol_apply,Function.update,h]
def cofactor {N:ℕ} (r:V N) (i:Fin N):Fin N→ℝ:=fun m=>(A r).adjugate i m
def axis {N:ℕ} (r:V N) (i:Fin N) (t:ℝ):ℝ:=D (Function.update r i t)
theorem polynomial_slice {N:ℕ} (r:V N) (i:Fin N) (t:ℝ):axis r i t=∑m:Fin N,cofactor r i m*basis m.val t := by
  rw [axis,D,change_column,←Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec];rfl
def d₁ {N:ℕ} (r:V N) (i:Fin N) (t:ℝ):ℝ:=∑m:Fin N,cofactor r i m*firstBasis m.val t
def d₂ {N:ℕ} (r:V N) (i:Fin N) (t:ℝ):ℝ:=∑m:Fin N,cofactor r i m*secondBasis m.val t
theorem first {N:ℕ} (r:V N) (i:Fin N) (t:ℝ):HasDerivAt (axis r i) (d₁ r i t) t := by
  rw [show axis r i=_ from funext (polynomial_slice r i)];unfold d₁
  exact HasDerivAt.fun_sum fun m _=>(basis_d m.val t).const_mul _
theorem second {N:ℕ} (r:V N) (i:Fin N) (t:ℝ):HasDerivAt (d₁ r i) (d₂ r i t) t:=
  HasDerivAt.fun_sum fun m _=>(basis_dd m.val t).const_mul _
def planar (f:ℝ→ℝ) (t:ℝ):ℝ:=deriv (deriv f) t+deriv f t/t
def pred {N:ℕ} (m:Fin N):Fin N:=⟨m.val-1,(Nat.sub_le _ _).trans_lt m.isLt⟩
theorem row_lowers {N:ℕ} (r:V N) (i:Fin N) (R:r i≠0):
    planar (axis r i) (r i)=∑m:Fin N,(4*(m.val:ℝ)^2)*(A r (pred m) i*cofactor r i m) := by
  have P:deriv (axis r i)=d₁ r i:=funext fun t=>(first r i t).deriv
  rw [planar,P,(second r i (r i)).deriv]
  simp only [d₁,d₂,Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro m _
  change _=4*(m.val:ℝ)^2*(basis (m.val-1) (r i)*cofactor r i m)
  linear_combination cofactor r i m*lowers m.val (r i) R
theorem sea_cancellation {N:ℕ} (r:V N) (m:Fin N):
    (4*(m.val:ℝ)^2)*∑i:Fin N,A r (pred m) i*cofactor r i m=0 := by
  change (4*(m.val:ℝ)^2)*((A r)*(A r).adjugate) (pred m) m=0
  rw [Matrix.mul_adjugate]
  by_cases h:m.val=0
  · simp [h]
  · have M:pred m≠m:=by intro e;have E:=congrArg Fin.val e;change m.val-1=m.val at E;omega
    simp [Matrix.one_apply,M]
theorem harmonic {N:ℕ} (r:V N) (R:∀i,r i≠0):
    (∑i:Fin N,planar (axis r i) (r i))=0 := by
  simp_rw [row_lowers _ _ (R _)];rw [Finset.sum_comm]
  apply Finset.sum_eq_zero;intro m _;rw [←Finset.mul_sum,sea_cancellation]
end AdS4CFT3.D4FluxHalfBPSAlternantLaplacian
#print axioms AdS4CFT3.D4FluxHalfBPSAlternantLaplacian.harmonic
