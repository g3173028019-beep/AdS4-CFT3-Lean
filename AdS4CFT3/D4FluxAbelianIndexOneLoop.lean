import AdS4CFT3.D4FluxAbelianAllOrderFock
import AdS4CFT3.RankOneBFHaar
import Mathlib.Algebra.Polynomial.Coeff

/-! # Coefficientwise localized rank-one S²×S¹ determinant

At any order d in the square root of the usual index fugacity,
the ordinary (not topologically twisted) oscillator determinant
is a finite product. Each bosonic derivative oscillator contributes
a truncated geometric progression; each fermionic one contributes
exactly its Pauli factor. Multiplying them and taking one coefficient
gives the signed trace of precisely the full d-shell of the global
Fock space. Gauge holonomy and both independent flavor Cartans are
retained. No analytic convergence claim or high-order test is used. -/
noncomputable section
namespace AdS4CFT3.D4FluxAbelianIndexOneLoop
open D4FluxAbelianAllOrderFock
open RankOneBF (T ch)
open Polynomial
def kind (a:Atom):ℂ:=if fermion a then -1 else 1
def amp (a:Atom) (r s:ℂ) (x:T):ℂ:=kind a*flav a r s*ch (charge1 a) x
def unitTerm {d:ℕ} (a:Local d) (r s:ℂ) (x:T) (j:Fin (cap a+1)):ℂ[X]:=
  C ((amp (includeAtom a) r s x)^j.val)*X^(j.val*deg (includeAtom a))
def line {d:ℕ} (a:Local d) (r s:ℂ) (x:T):ℂ[X]:=∑j,unitTerm a r s x j
def determinant (d:ℕ) (r s:ℂ) (x:T):ℂ[X]:=∏a:Local d,line a r s x
theorem range_line {d:ℕ} (a:Local d) (r s:ℂ) (x:T):
    line a r s x=∑j∈Finset.range (cap a+1),C (amp (includeAtom a) r s x^j)*X^(j*deg (includeAtom a)) :=
  Fin.sum_univ_eq_sum_range (fun j:ℕ=>C (amp (includeAtom a) r s x^j)*X^(j*deg (includeAtom a))) _
theorem fermion_line {d:ℕ} (a:Local d) (H:fermion (includeAtom a)=true) (r s:ℂ) (x:T):
    line a r s x=1-C (flav (includeAtom a) r s*ch (charge1 (includeAtom a)) x)*X^(deg (includeAtom a)) := by
  rw [range_line];simp [cap,H,Finset.sum_range_succ,amp,kind];ring
theorem boson_line {d:ℕ} (a:Local d) (H:fermion (includeAtom a)=false) (r s:ℂ) (x:T):
    line a r s x=∑j∈Finset.range (d/deg (includeAtom a)+1),
      (C (flav (includeAtom a) r s*ch (charge1 (includeAtom a)) x)*X^(deg (includeAtom a)))^j := by
  rw [range_line]
  simp only [cap,H,Bool.false_eq_true,ite_false,amp,kind,one_mul,mul_pow,map_pow,←pow_mul]
  apply Finset.sum_congr rfl;intro i _;rw [Nat.mul_comm i,←map_pow (Polynomial.C:ℂ→+*Polynomial ℂ) (flav (includeAtom a) r s*ch (charge1 (includeAtom a)) x) i,mul_pow]
theorem power (q:ℤ) (j:ℕ) (x:T):ch q x^j=ch ((j:ℤ)*q) x := by
  induction j with
  | zero=>simp [AddCircle.fourier_zero]
  | succ j ih=>rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,AddCircle.fourier_add]
theorem sumPhase {I:Type*} (S:Finset I) (q:I→ℤ) (x:T): (∏i∈S,ch (q i) x)=ch (∑i∈S,q i) x := by
  classical
  induction S using Finset.induction with
  | empty=>simp [AddCircle.fourier_zero]
  | insert i s notin ih=>simp only [Finset.sum_insert notin,Finset.prod_insert notin,ih,AddCircle.fourier_add]
theorem amp_product {d:ℕ} (v:State d) (r s:ℂ) (x:T):
    (∏a:Local d,(amp (includeAtom a) r s x)^(v a).val)=sign v*spin r s v*ch (electric v) x := by
  simp only [amp,mul_pow,Finset.prod_mul_distrib,power,sumPhase,kind,sign,spin,electric]
theorem packets {d:ℕ} (v:State d) (r s:ℂ) (x:T):
    (∏a:Local d,unitTerm a r s x (v a))=C (sign v*spin r s v*ch (electric v) x)*X^(D4FluxAbelianAllOrderFock.degree v) := by
  simp only [unitTerm,Finset.prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum,amp_product,D4FluxAbelianAllOrderFock.degree]
theorem expand (d:ℕ) (r s:ℂ) (x:T):
    determinant d r s x=∑v:State d,C (sign v*spin r s v*ch (electric v) x)*X^(D4FluxAbelianAllOrderFock.degree v) := by
  unfold determinant line;rw [Fintype.prod_sum];simp_rw [packets]
def shell (d:ℕ):Finset (State d):=Finset.univ.filter (fun v=>D4FluxAbelianAllOrderFock.degree v=d)
theorem coefficient (d:ℕ) (r s:ℂ) (x:T):
    (determinant d r s x).coeff d=∑v∈shell d,sign v*spin r s v*ch (electric v) x := by
  rw [expand,Polynomial.finsetSum_coeff];simp only [coeff_C_mul_X_pow,shell,Finset.sum_filter];simp [eq_comm]
end AdS4CFT3.D4FluxAbelianIndexOneLoop
#print axioms AdS4CFT3.D4FluxAbelianIndexOneLoop.coefficient
