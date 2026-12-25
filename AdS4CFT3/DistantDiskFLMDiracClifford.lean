import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Actual four-component Euclidean bulk Dirac Clifford representation

The Euclidean continuation of the AdS₄ massless Dirac propagator
needs four complex components and complementary radial projectors,
not a three-dimensional two-component ansatz. Use explicit Pauli
blocks and check the full Clifford products, then identify the
rank-two boundary subspaces.
-/
noncomputable section
open Complex Matrix
open scoped BigOperators
namespace AdS4CFT3.DistantDiskFLM.DiracImage

abbrev V:=Fin 4→ℝ
abbrev M:=Matrix (Fin 4) (Fin 4) ℂ

def perm (i a : Fin 4) : Fin 4 :=
  if i=0 then a else if i=3 then (![2,3,0,1]:Fin 4→Fin 4) a else (![3,2,1,0]:Fin 4→Fin 4) a
def phase (i a : Fin 4) : ℂ :=
  if i=0 then (if a=0∨a=1 then 1 else -1)
  else if i=1 then 1
  else if i=2 then (if a=0∨a=2 then -I else I)
  else if a=0∨a=2 then 1 else -1

def gamma (i : Fin 4) : M := fun a b=>if b=perm i a then phase i a else 0
def δ (i j : Fin 4) : ℝ:=if i=j then 1 else 0
def normSq (X : V) := ∑i:Fin 4,(X i)^2
def slash (X : V) : M := ∑i:Fin 4,((X i:ℝ):ℂ) • gamma i
def radialP (s : ℝ) : M := (1/2:ℂ) • ((1:M)+(s:ℂ) • gamma 0)

theorem product_apply (i j a b : Fin 4) :
    (gamma i*gamma j) a b=if b=perm j (perm i a) then phase i a*phase j (perm i a) else 0 := by
  rw [Matrix.mul_apply]
  simp only [gamma]
  rw [Finset.sum_eq_single (perm i a)]
  · simp [mul_ite]
  · intro b _ H; simp [H]
  · simp

theorem perm_comm (i j a : Fin 4) : perm j (perm i a)=perm i (perm j a) := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> norm_num [perm]

theorem perm_square (i a : Fin 4) : perm i (perm i a)=a := by
  fin_cases i <;> fin_cases a <;> norm_num [perm]

theorem phase_square (i a : Fin 4) : phase i a*phase i (perm i a)=1 := by
  fin_cases i <;> fin_cases a <;> norm_num [perm,phase,Complex.I_mul_I]

theorem phase_anti {i j : Fin 4} (D : i≠j) (a : Fin 4) :
    phase i a*phase j (perm i a)+phase j a*phase i (perm j a)=0 := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> norm_num [perm,phase,Complex.I_mul_I] at *

theorem gamma_square (i : Fin 4) : gamma i*gamma i=1 := by
  ext a b; rw [product_apply,phase_square,perm_square,Matrix.one_apply]; simp [eq_comm]

theorem clifford (i j : Fin 4) :
    gamma i*gamma j+gamma j*gamma i=(2*(δ i j:ℂ)) • (1:M) := by
  by_cases D:i=j
  · subst j; rw [gamma_square]; simp [δ,two_smul]
  ext a b; simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [product_apply,product_apply,perm_comm i j a]
  by_cases B : b=perm i (perm j a)
  · simp [B,phase_anti D,δ,D]
  · simp [B,δ,D]

theorem radial_projector_idempotent {s : ℝ} (S : s^2=1) : radialP s*radialP s=radialP s := by
  have SC : (s:ℂ)^2=1:=by exact_mod_cast S
  unfold radialP
  simp only [smul_mul_assoc,mul_smul_comm,mul_add,add_mul,Matrix.one_mul,Matrix.mul_one,
    gamma_square,smul_smul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  linear_combination (norm:=ring_nf) ((1:M) i j)/4*SC

theorem complementary : radialP 1+radialP (-1)=1 := by
  unfold radialP; ext i j; simp [Matrix.smul_apply,Matrix.add_apply]; ring

theorem radial_eigenspaces (s : ℝ) (S : s^2=1) :
    gamma 0*radialP s=(s:ℂ) • radialP s := by
  have SC : (s:ℂ)^2=1:=by exact_mod_cast S
  unfold radialP
  simp only [mul_smul_comm,mul_add,Matrix.mul_one,gamma_square,smul_smul]
  ext i j; simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring_nf; rw [SC]; ring

theorem boundary_rank : Matrix.trace (radialP 1)=2 ∧ Matrix.trace (radialP (-1))=2 := by
  norm_num [Matrix.trace,Fin.sum_univ_four,radialP,gamma,perm,phase]

#print axioms clifford
#print axioms radial_projector_idempotent
#print axioms boundary_rank
end AdS4CFT3.DistantDiskFLM.DiracImage
