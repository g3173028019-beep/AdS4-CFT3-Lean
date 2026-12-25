import AdS4CFT3.DibaryonDeterminant
import AdS4CFT3.ProjectiveBiform
/-! Alternating open ABJM words in actual matrix fields. Independent
permutations of all holomorphic and antiholomorphic slots are averaged,
so no ordering convention is hidden inside a commuting flavor monomial. -/
noncomputable section
namespace AdS4CFT3.DibaryonOpenWords
open ABJM Matrix Complex
open scoped BigOperators ComplexConjugate
abbrev Y (N:ℕ):=Fin 3→ColorMatrix N
def scalar {N:ℕ} (c:ℂ):ColorMatrix N:=c • 1
def chain {N:ℕ}:(j:ℕ)→(Fin (j+1)→ColorMatrix N)→(Fin j→ColorMatrix N)→ColorMatrix N
  | 0,H,_=>H 0
  | j+1,H,A=>H 0*star (A 0)*chain j (fun i=>H i.succ) (fun i=>A i.succ)
theorem scalar_product {N:ℕ} (a b c:ℂ):scalar (N:=N) a*star (scalar b)*scalar c=scalar (a*conj b*c):=by
  simp [scalar,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul];congr 1;ring
theorem chain_scalar (N j:ℕ) (h:Fin (j+1)→ℂ) (a:Fin j→ℂ):
    chain j (fun i=>scalar (N:=N) (h i)) (fun i=>scalar (a i))=scalar ((∏i,h i)*(∏i,conj (a i))):=by
  induction j with
  | zero=>simp [chain]
  | succ j ih=>
    rw [chain,ih,scalar_product,Fin.prod_univ_succ h,Fin.prod_univ_succ (fun i=>conj (a i))]
    congr 1;ring
def gauge {N:ℕ} (u:UN N×UN N):ColorMatrix N→ₗ[ℂ]ColorMatrix N where
  toFun:=bifundamental u
  map_add' X Y:=by simp [bifundamental,mul_add,add_mul]
  map_smul' s X:=by simp [bifundamental,smul_mul_assoc,mul_smul_comm]
theorem chain_gauge {N:ℕ} (u:UN N×UN N) (j:ℕ) (h:Fin (j+1)→ColorMatrix N) (a:Fin j→ColorMatrix N):
    chain j (fun i=>gauge u (h i)) (fun i=>gauge u (a i))=gauge u (chain j h a):=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [chain,ih,chain];exact triple_product_covariant u _ _ _
theorem chain_scale {N:ℕ} (r:ℂ) (j:ℕ) (h:Fin (j+1)→ColorMatrix N) (a:Fin j→ColorMatrix N):
    chain j (fun i=>r • h i) (fun i=>r • a i)=(r^(j+1)*conj r^j) • chain j h a:=by
  induction j with
  | zero=>simp [chain]
  | succ j ih=>
    rw [chain,ih,chain];simp only [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
    change _ = _;rw [show star r=conj r from rfl];congr 1 <;> ring
def avg {T:Type*} [Fintype T] {N:ℕ} (f:T→ColorMatrix N):ColorMatrix N:=(Fintype.card T:ℂ)⁻¹ • ∑i,f i
theorem avg_const {T:Type*} [Fintype T] [Nonempty T] {N:ℕ} (c:ColorMatrix N):
    avg (fun _:T=>c)=c:=by
  have h:(Fintype.card T:ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  rw [avg,Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ h,one_smul]
theorem avg_map {T:Type*} [Fintype T] {N:ℕ} (A:ColorMatrix N→ₗ[ℂ]ColorMatrix N) (f:T→ColorMatrix N):
    avg (fun i=>A (f i))=A (avg f):=by rw [avg,avg,map_smul,map_sum]
theorem avg_scale {T:Type*} [Fintype T] {N:ℕ} (r:ℂ) (f:T→ColorMatrix N):
    avg (fun i=>r • f i)=r • avg f:=by rw [avg,avg,←Finset.smul_sum,smul_comm]
def symm {N:ℕ} (j:ℕ) (h:Fin (j+1)→ColorMatrix N) (a:Fin j→ColorMatrix N):ColorMatrix N:=
  avg (fun σ:Equiv.Perm (Fin (j+1))=>avg fun π:Equiv.Perm (Fin j)=>chain j (h∘σ) (a∘π))
theorem sym_scalar (N j:ℕ) (h:Fin (j+1)→ℂ) (a:Fin j→ℂ):
    symm j (fun i=>scalar (N:=N) (h i)) (fun i=>scalar (a i))=scalar ((∏i,h i)*(∏i,conj (a i))):=by
  have E (σ:Equiv.Perm (Fin (j+1))) (π:Equiv.Perm (Fin j)):
      chain j ((fun i=>scalar (N:=N) (h i))∘σ) ((fun i=>scalar (a i))∘π)=scalar ((∏i,h i)*(∏i,conj (a i))):=by
    change chain j (fun i=>scalar (h (σ i))) (fun i=>scalar (a (π i)))=_
    rw [chain_scalar,Equiv.prod_comp σ h,Equiv.prod_comp π (fun i=>conj (a i))]
  simp only [symm,E,avg_const]
theorem sym_gauge {N:ℕ} (u:UN N×UN N) (j:ℕ) (h:Fin (j+1)→ColorMatrix N) (a:Fin j→ColorMatrix N):
    symm j (fun i=>gauge u (h i)) (fun i=>gauge u (a i))=gauge u (symm j h a):=by
  unfold symm;simp only [Function.comp_def,chain_gauge,avg_map]
theorem sym_scale {N:ℕ} (r:ℂ) (j:ℕ) (h:Fin (j+1)→ColorMatrix N) (a:Fin j→ColorMatrix N):
    symm j (fun i=>r • h i) (fun i=>r • a i)=(r^(j+1)*conj r^j) • symm j h a:=by
  unfold symm;simp only [Function.comp_def,chain_scale,avg_scale]
end AdS4CFT3.DibaryonOpenWords
#print axioms AdS4CFT3.DibaryonOpenWords.sym_scalar
#print axioms AdS4CFT3.DibaryonOpenWords.sym_gauge
#print axioms AdS4CFT3.DibaryonOpenWords.sym_scale
