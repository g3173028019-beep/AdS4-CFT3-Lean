import AdS4CFT3.TwistedBetheWallKernel
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Logic.Equiv.Fin.Basic
/-!
# Nonvanishing common grounded cofactor of the physical return operator

Fixing one color removes the exact translation zero mode. All its
principal cofactors agree, and the shared value is nonzero by dissipation,
not by assuming a gap or assuming that the Jacobian is Hermitian.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open Matrix Finset

open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def grounded (T : Matrix ι ι ℂ) (p : ι) :
    Matrix {i : ι // i ≠ p} {i : ι // i ≠ p} ℂ :=
  T.submatrix Subtype.val Subtype.val

def groundExtend (p : ι) (z : {i : ι // i ≠ p} → ℂ) (i : ι) : ℂ :=
  if h : i=p then 0 else z ⟨i,h⟩

theorem extend_mul {T : Matrix ι ι ℂ} (p : ι) (z : {i : ι // i ≠ p} → ℂ)
    (i : {i : ι // i ≠ p}) :
    (T *ᵥ groundExtend p z) i = (grounded T p *ᵥ z) i := by
  change (∑ j, T i j * groundExtend p z j) = ∑ j : {j : ι // j≠p}, T i j * z j
  rw [Fintype.sum_eq_add_sum_subtype_ne _ p]
  simp [groundExtend]
  apply Finset.sum_congr rfl
  intro j _
  simp [j.property]

theorem grounded_regular {T : Matrix ι ι ℂ} (p : ι)
    (col : (1:ι→ℂ) ᵥ* T = 0)
    (kerT : ∀ q : ι→ℂ, T *ᵥ q = 0 → ∃ c, q = fun _ => c) :
    (grounded T p).det ≠ 0 := by
  intro bad
  obtain ⟨v,nz,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  let x := groundExtend p v
  have hz (i : {j : ι // j≠p}) : (T *ᵥ x) i = 0 := by
    exact (extend_mul p v i).trans (congrFun hv i)
  have total : ∑ j,(T *ᵥ x) j = 0 := by
    have e := Matrix.dotProduct_mulVec (1:ι→ℂ) T x
    rw [col,zero_dotProduct] at e
    simpa only [dotProduct,Pi.one_apply,one_mul] using e
  rw [Fintype.sum_eq_add_sum_subtype_ne _ p] at total
  simp only [hz,sum_const_zero,add_zero] at total
  have null : T *ᵥ x = 0 := by
    funext i
    by_cases e : i=p
    · subst i; exact total
    · exact hz ⟨i,e⟩
  obtain ⟨c,hc⟩ := kerT x null
  have zc : c=0 := by
    have u := congrFun hc p
    simpa [x,groundExtend] using u.symm
  apply nz
  funext i
  have e := congrFun hc i
  simpa [x,groundExtend,i.property,zc] using e

theorem physical_grounded_regular {N : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin N → Fin N → ℂ) (Y : ∀ i j, i≠j → 0 < -(g i j).im) (p : Fin N) :
    (grounded (wallTransfer (jMatrix (k:ℂ) (removeSelf g))) p).det ≠ 0 := by
  apply grounded_regular p
  · exact transfer_column_balance (by exact_mod_cast hk) _ (excised_regular hk Y)
  · exact fun q => (excised_transfer_kernel (by have := p.isLt; omega) hk g Y q).1

/-- Numerical cofactor with the same row and column deleted. Its sign
does not depend on any orientation convention. -/
def principalCap {n : ℕ} (T : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (p : Fin (n+1)) : ℂ := (T.submatrix p.succAbove p.succAbove).det

theorem cap_of_grounded {n : ℕ} (T : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (p : Fin (n+1)) : principalCap T p = (grounded T p).det := by
  have e := Matrix.det_submatrix_equiv_self (finSuccAboveEquiv p) (grounded T p)
  exact e

theorem principalCap_constant {n : ℕ} (T : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (row : T *ᵥ 1 = 0) (col : (1 : Fin (n+1)→ℂ) ᵥ* T = 0)
    (p q : Fin (n+1)) : principalCap T p = principalCap T q := by
  have sr (i : Fin (n+1)) : ∑ j,T i j=0 := by
    simpa [Matrix.mulVec,dotProduct] using congrFun row i
  have sc (j : Fin (n+1)) : ∑ i,T i j=0 := by
    simpa [Matrix.vecMul,dotProduct] using congrFun col j
  let C := T.submatrix id p.succAbove
  have cs : ∑ j,C j = 0 := by
    funext i
    change (∑ j : Fin (n+1), fun a : Fin n => T j (p.succAbove a)) i = 0
    rw [Finset.sum_apply]
    exact sc (p.succAbove i)
  let R := T.submatrix q.succAbove id
  have rs (i : Fin n) : ∑ j,R i j = 0 := sr (q.succAbove i)
  have X := Matrix.submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det C cs p q
  have Y := Matrix.submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det' R rs p q
  change principalCap T p =
    Int.negOnePow ((p:ℤ)-(q:ℤ)) • (T.submatrix q.succAbove p.succAbove).det at X
  change (T.submatrix q.succAbove p.succAbove).det =
    Int.negOnePow ((p:ℤ)-(q:ℤ)) • principalCap T q at Y
  rw [X,Y,smul_smul,Int.units_mul_self,one_smul]

theorem physical_cap {n : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin (n+1) → Fin (n+1) → ℂ) (Y : ∀ i j, i≠j → 0 < -(g i j).im) :
    let T := wallTransfer (jMatrix (k:ℂ) (removeSelf g))
    principalCap T 0 ≠ 0 ∧ ∀ p, principalCap T p = principalCap T 0 := by
  dsimp only
  have nz := excised_regular hk Y
  have kc : (k:ℂ)≠0 := by exact_mod_cast hk
  exact ⟨(cap_of_grounded _ 0).symm ▸ physical_grounded_regular hk g Y 0,
    fun p => principalCap_constant _ (transfer_null kc _ nz)
      (transfer_column_balance kc _ nz) p 0⟩

#print axioms physical_grounded_regular
#print axioms physical_cap
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
