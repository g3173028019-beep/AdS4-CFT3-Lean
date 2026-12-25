import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Multiplication of finite-rank holomorphic dressed eigenvalue alternants

The variables are the actual one-flavor Cartan coordinates of ABJM,
with (w_j=z_{j,a}^k). The alternants are polynomials, not radial
Laguerre eigenfunctions, and no equality with a quantum monopole OPE is
presumed. The finite-rank power sum acts by raising one exponent by d,
including annihilation whenever the raised occupation violates Pauli
exclusion. The derivation is before dividing by the filled-sea
Vandermonde, so is valid also on coincidence and zero strata. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualDressedAlternantPieri
open Matrix
abbrev Profile (N:ℕ):=Fin N→ℕ
abbrev Polys (N:ℕ):=MvPolynomial (Fin N × Fin 4) ℂ
def w {N:ℕ} (k:ℕ) (a:Fin 4) (j:Fin N):Polys N:=MvPolynomial.X (j,a)^k
def raise {N:ℕ} (u:Profile N) (d:ℕ) (i:Fin N):Profile N:=
  fun l=>u l+if l=i then d else 0
def alt {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N):Polys N:=
  Matrix.det (Matrix.of (fun i j=>w k a j^u i))
def powerSum {N:ℕ} (k:ℕ) (a:Fin 4) (d:ℕ):Polys N:=
  ∑j:Fin N,w k a j^d
theorem raise_product {N:ℕ} (k d:ℕ) (a:Fin 4) (u:Profile N)
    (p:Equiv.Perm (Fin N)) (j:Fin N):
    (∏l:Fin N,w k a l^raise u d (p j) (p l))=
    (∏l:Fin N,w k a l^u (p l))*w k a j^d := by
  classical
  simp only [raise,pow_add,Finset.prod_mul_distrib,p.injective.eq_iff]
  congr 1
  rw [Finset.prod_eq_single j] <;> simp_all
/-- Finite-N signed single-occupation shift for every actual power sum. -/
theorem powerSum_action {N:ℕ} (k d:ℕ) (a:Fin 4) (u:Profile N):
    powerSum (N:=N) k a d * alt k a u=∑i:Fin N,alt k a (raise u d i) := by
  classical
  unfold powerSum alt
  simp only [Matrix.det_apply',Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
  calc
    _=∑p:Equiv.Perm (Fin N),∑j:Fin N,
      (↑↑(Equiv.Perm.sign p):Polys N)*(∏l:Fin N,w k a l^raise u d (p j) (p l)):=by
        apply Finset.sum_congr rfl;intro p _
        apply Finset.sum_congr rfl;intro j _
        rw [raise_product];ring
    _=∑p:Equiv.Perm (Fin N),∑i:Fin N,
      (↑↑(Equiv.Perm.sign p):Polys N)*(∏l:Fin N,w k a l^raise u d i (p l)):=by
        apply Finset.sum_congr rfl;intro p _
        exact Equiv.sum_comp p (fun i=>(↑↑(Equiv.Perm.sign p):Polys N)*(∏l:Fin N,w k a l^raise u d i (p l)))
    _=_:=Finset.sum_comm
theorem repeated_zero {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N)
    {i j:Fin N} (h:i≠j) (e:u i=u j):alt k a u=0:=by
  unfold alt;apply Matrix.det_zero_of_row_eq h
  funext l;change w k a l ^ u i = w k a l ^ u j;rw [e]
/-- With one-unit raising, crossing another fermion is impossible:
    the only rejected transition is an exactly repeated exponent. -/
theorem one_raise_monotone {N:ℕ} {u:Profile N} (hu:StrictMono u) (i:Fin N):
    Monotone (raise u 1 i):=by
  intro j l h
  rcases eq_or_lt_of_le h with e|e
  · rw [e]
  · have H:=hu e
    simp only [raise];split_ifs <;> omega
theorem rejected_one_raise {N:ℕ} (k:ℕ) (a:Fin 4) {u:Profile N}
    (hu:StrictMono u) (i:Fin N) (h:¬StrictMono (raise u 1 i)):
    alt k a (raise u 1 i)=0:=by
  by_contra nz
  apply h
  intro j l jl
  apply lt_of_le_of_ne (one_raise_monotone hu i jl.le)
  intro eq
  exact nz (repeated_zero k a (raise u 1 i) jl.ne eq)
theorem actual_one_box_rule {N:ℕ} (k:ℕ) (a:Fin 4) {u:Profile N}
    (hu:StrictMono u):
    powerSum (N:=N) k a 1 * alt k a u=
      ∑i∈Finset.univ.filter (fun i=>StrictMono (raise u 1 i)),alt k a (raise u 1 i):=by
  classical
  rw [powerSum_action,Finset.sum_filter]
  apply Finset.sum_congr rfl;intro i _
  by_cases h:StrictMono (raise u 1 i)
  · simp [h]
  · simp [h,rejected_one_raise k a hu i h]
theorem sum_raise {N:ℕ} (u:Profile N) (d:ℕ) (i:Fin N):
    ∑j,raise u d i j=(∑j,u j)+d:=by
  classical
  simp [raise,Finset.sum_add_distrib]
end AdS4CFT3.D4FluxActualDressedAlternantPieri
#print axioms AdS4CFT3.D4FluxActualDressedAlternantPieri.powerSum_action
#print axioms AdS4CFT3.D4FluxActualDressedAlternantPieri.actual_one_box_rule
