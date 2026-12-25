import AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors
import AdS4CFT3.D4FluxActualDressedAlternantPieri
import Mathlib.LinearAlgebra.Vandermonde

/-! # Holomorphic finite-rank Schur representatives genuinely exist

The alternant of any nonnegative occupation is divisible by the
filled-sea Vandermonde in the polynomial ring in the *effective*
eigenvalue coordinates. Consequently its quotient extends globally
over coincidence loci. Pulling back by (w_i=z_{i,a}^k) yields the
physical one-flavor dressed Cartan representative, without rational
functions, branch choices or analytic continuation. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSchurQuotient
open Matrix MvPolynomial
open D4FluxActualEigenvalueDiagonalFactors (P collapse collapse_X diagonalProduct diagonalProduct_dvd factor)
open D4FluxActualDressedAlternantPieri (Profile Polys w alt)
def numerator {N:ℕ} (u:Profile N):P N:=
  det (Matrix.of fun i j=>(X j)^u i)
def sea (N:ℕ):P N:=numerator (fun i:Fin N=>i.val)
def dress {N:ℕ} (k:ℕ) (a:Fin 4):P N→ₐ[ℂ] Polys N:=aeval (w k a)
theorem sea_product (N:ℕ):sea N=diagonalProduct N:=by
  classical
  rw [sea,numerator]
  have T:Matrix.of (fun i j:Fin N=>(X j:P N)^i.val)=(vandermonde (fun j:Fin N=>(X j:P N)))ᵀ:=by ext i j;rfl
  rw [T,det_transpose,det_vandermonde,diagonalProduct,
      ←Finset.prod_subtype ((Finset.univ:Finset (Fin N × Fin N)).filter (fun p=>p.1<p.2)) (by simp) (fun p=>factor p.1 p.2)]
  rw [Finset.prod_filter,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl;intro i _
  change (∏ j ∈ Finset.Ioi i, ((X j:P N)-X i))=∏j:Fin N,if i<j then X j-X i else 1
  rw [←Finset.prod_filter]
  congr 1;ext j;simp
theorem sea_ne (N:ℕ):sea N≠0:=sea_product N ▸ D4FluxActualEigenvalueDiagonalFactors.diagonalProduct_nonzero N
theorem collision_zero {N:ℕ} (u:Profile N) (i j:Fin N) (h:i<j):
    collapse i j (numerator u)=0:=by
  rw [numerator,AlgHom.map_det]
  apply det_zero_of_column_eq h.ne
  intro l
  change collapse i j (X i^u l)=collapse i j (X j^u l)
  simp [map_pow,collapse_X,D4FluxActualEigenvalueDiagonalFactors.merge,h.ne]
theorem sea_divides {N:ℕ} (u:Profile N):sea N ∣ numerator u:=by
  rw [sea_product];exact diagonalProduct_dvd _ (collision_zero u)
/-- Canonical global polynomial quotient. The unique existence below
    makes this independent of the choice of a divisibility witness. -/
def schur {N:ℕ} (u:Profile N):P N:=Classical.choose (sea_divides u)
theorem bialternant {N:ℕ} (u:Profile N):sea N*schur u=numerator u:=
  (Classical.choose_spec (sea_divides u)).symm
theorem schur_unique {N:ℕ} (u:Profile N) (p:P N) (h:sea N*p=numerator u):
    p=schur u:=by
  exact mul_left_cancel₀ (sea_ne N) (h.trans (bialternant u).symm)
theorem rejected {N:ℕ} (u:Profile N) {i j:Fin N} (h:i≠j) (e:u i=u j):
    schur u=0:=by
  symm;apply schur_unique
  rw [mul_zero,numerator,det_zero_of_row_eq h]
  funext l;change X l^u i=X l^u j;rw [e]
theorem vacuum {N:ℕ}:schur (fun i:Fin N=>i.val)=1:=by
  symm;apply schur_unique;simp [sea]
def dressedSchur {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N):Polys N:=dress k a (schur u)
theorem dress_num {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N):
    dress k a (numerator u)=alt k a u:=by
  rw [numerator,AlgHom.map_det,alt]
  congr 1;apply Matrix.ext;intro i j
  change dress k a (X j^u i)=w k a j^u i
  simp [dress]
theorem actual_bialternant {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N):
    alt k a (fun i:Fin N=>i.val)*dressedSchur k a u=alt k a u:=by
  simpa [sea,map_mul,dressedSchur,dress_num] using congrArg (dress k a) (bialternant u)
theorem actual_sea_ne {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4):
    alt k a (fun i:Fin N=>i.val)≠0:=by
  change det (Matrix.of (fun i j:Fin N=>w k a j^i.val))≠0
  have T:Matrix.of (fun i j:Fin N=>w k a j^i.val)=(vandermonde (fun j:Fin N=>w k a j))ᵀ:=by ext i j;rfl
  rw [T,det_transpose,det_vandermonde_ne_zero_iff]
  intro i j e
  by_contra h
  have E:=congrArg (MvPolynomial.eval (R:=ℂ) (fun l:Fin N × Fin 4=>if l=(i,a) then 1 else 0)) e
  simp [w,h,Ne.symm h,NeZero.ne k] at E
/-- The globally regular dressed Schur state obeys the genuine polynomial
    all-degree power sum transition; the numerator rule has been
    cancelled only in the domain of polynomials. -/
theorem actual_powerSum_action {N:ℕ} (k d:ℕ) [NeZero k] (a:Fin 4) (u:Profile N):
    D4FluxActualDressedAlternantPieri.powerSum (N:=N) k a d*dressedSchur k a u=
      ∑i:Fin N,dressedSchur k a (D4FluxActualDressedAlternantPieri.raise u d i):=by
  apply mul_left_cancel₀ (actual_sea_ne k a)
  rw [←mul_assoc,mul_comm (alt k a _),mul_assoc,actual_bialternant,Finset.mul_sum]
  simp_rw [actual_bialternant]
  exact D4FluxActualDressedAlternantPieri.powerSum_action k d a u
theorem actual_oneBox_action {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4)
    {u:Profile N} (hu:StrictMono u):
    D4FluxActualDressedAlternantPieri.powerSum (N:=N) k a 1*dressedSchur k a u=
    ∑i∈Finset.univ.filter (fun i=>StrictMono
      (D4FluxActualDressedAlternantPieri.raise u 1 i)),
        dressedSchur k a (D4FluxActualDressedAlternantPieri.raise u 1 i):=by
  classical
  apply mul_left_cancel₀ (actual_sea_ne k a)
  rw [←mul_assoc,mul_comm (alt k a _),mul_assoc,actual_bialternant,Finset.mul_sum]
  simp_rw [actual_bialternant]
  exact D4FluxActualDressedAlternantPieri.actual_one_box_rule k a hu
end AdS4CFT3.D4FluxActualSchurQuotient
#print axioms AdS4CFT3.D4FluxActualSchurQuotient.actual_bialternant
#print axioms AdS4CFT3.D4FluxActualSchurQuotient.actual_oneBox_action
