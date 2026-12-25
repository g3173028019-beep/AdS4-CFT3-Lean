import AdS4CFT3.DistantDiskFLMCurrentTail
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Spinor contribution to the distant-ball modular exchange

The independent spinor replica input is the contraction of two
Dirac propagators against the bilinear normal factors, with the
fermionic factor 2 in arXiv:2103.15847 eqs. (4.17)–(4.18).
Use explicit real 2×2 Clifford matrices for Lorentzian signature
(−,+,+); then the four-slash trace is computed, not inserted as
a representation dimension. A complex Dirac spinor has the stated
factor 2; a different reality constraint requires a separate
species normalization.
-/
noncomputable section
open Real Set Filter Matrix
open scoped Topology BigOperators
namespace AdS4CFT3.DistantDiskFLM.Vector.Spinor

abbrev M:=Matrix (Fin 2) (Fin 2) ℝ
def gamma0 : M := !![0,1;-1,0]
def gamma1 : M := !![0,1;1,0]
def gamma2 : M := !![1,0;0,-1]
def slash (n : V) : M := !![n 2,n 0+n 1;-n 0+n 1,-n 2]

theorem actual_slash (n : V) : slash n=n 0 • gamma0+n 1 • gamma1+n 2 • gamma2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [slash,gamma0,gamma1,gamma2] <;> ring

theorem clifford (n m : V) : slash n*slash m+slash m*slash n=(2*pair n m) • (1:M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [slash,Matrix.mul_apply,Fin.sum_univ_two,pair] <;> ring

theorem slash_square (n : V) : slash n*slash n=pair n n • (1:M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [slash,Matrix.mul_apply,Fin.sum_univ_two,pair] <;> ring

theorem double_trace (n m : V) : Matrix.trace (slash n*slash m)=2*pair n m := by
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,slash,pair]; ring

theorem inverse_sandwich (m l : V) : slash l*slash m*slash l=(2*pair m l)•slash l-(pair l l)•slash m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [slash,Matrix.mul_apply,Fin.sum_univ_two,pair] <;> ring

theorem four_slash {l : V} (L : pair l l=1) (n m : V) :
    Matrix.trace (slash n*slash l*slash m*slash l)=2*orientation n m l := by
  rw [show slash n*slash l*slash m*slash l=slash n*(slash l*slash m*slash l) by simp [mul_assoc],
    inverse_sandwich m l,L,one_smul,mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    double_trace,double_trace]; unfold orientation; ring

def diracExchange (d r R x : ℝ) (n m l : V) :=
  2*coefficient d*(r*R)^(2*d)*x^(4*d)*Matrix.trace (slash n*slash l*slash m*slash l)

theorem actual_dirac (d r R x : ℝ) {l : V} (L : pair l l=1) (n m : V) :
    diracExchange d r R x n m l=4*coefficient d*orientation n m l*(r*R)^(2*d)*x^(4*d) := by
  unfold diracExchange; rw [four_slash L]; ring

theorem massless_bulk_spinor (r R x : ℝ) {l : V} (L : pair l l=1) (n m : V) :
    diracExchange (3/2) r R x n m l=32/35*orientation n m l*(r*R)^3*x^6 := by
  rw [actual_dirac (3/2) r R x L,bf_and_unitarity.1]
  norm_num [Real.rpow_ofNat] <;> ring

theorem same_time_massless (r R x : ℝ) :
    diracExchange (3/2) r R x ![1,0,0] ![1,0,0] sep=32/35*(r*R)^3*x^6 := by
  rw [massless_bulk_spinor r R x (by norm_num [sep,pair])]; norm_num [orientation,sep,pair]

theorem orientation_excess {r R x : ℝ} (rp : 0<r) (Rp : 0<R) (xp : 0<x) {n m : V}
    (N : future n) (V1 : future m) :
    diracExchange (3/2) r R x ![1,0,0] ![1,0,0] sep≤diracExchange (3/2) r R x n m sep := by
  rw [same_time_massless,massless_bulk_spinor r R x (by norm_num [sep,pair])]
  have J:=mul_le_mul_of_nonneg_right (orientation_ge_one N V1)
    (show 0≤(32/35:ℝ)*(r*R)^3*x^6 by positivity)
  nlinarith only [J]

#print axioms clifford
#print axioms four_slash
#print axioms massless_bulk_spinor
end AdS4CFT3.DistantDiskFLM.Vector.Spinor
