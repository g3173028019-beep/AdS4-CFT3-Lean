import AdS4CFT3.D4FluxAllSpinOrbifoldTrace
import AdS4CFT3.D4FluxAxialVacuumNormalization

/-! # Full massless multiplet on the canonical M2 lens

The six field representations at level zero are obtained from the same
D₄ axial numerator used for massive fields; their characters are certified
by exact polynomial multiplication. A k>2 quotient preserves 1 graviton,
6 gravitini, 16 vectors, 26 spin-1/2 fields and 15+15 scalars. Thus the
massless bulk multiplet has 64 bosonic and 64 fermionic propagating real
polarizations; k=1,2 give 128 of each. Nonzero charge ±2 is projected in
exactly when k divides two. These are field degeneracies, not a loop-index
supertrace or a statement about alternate spin structures. -/
noncomputable section
namespace AdS4CFT3.D4FluxMasslessSupergravityOrbifold
open Polynomial (C X)
open D4FluxSpinEightAxialWeyl (P IsCharacter vacuum numerator denominator character exponents minor vandermonde)
open D4FluxElevenDimensionalKKFields (Label table primary chargeBound allowed fermion helicities)
open D4FluxAllSpinOrbifoldTrace (retained field)
def triplet (charged neutral:ℚ):P:=C charged+C neutral*X^2+C charged*X^4
def cert (w:Label) (a b:ℚ):Prop:=IsCharacter w (triplet a b)
theorem gravitino:cert ⟨0,0,0,1⟩ 1 6 := by
  norm_num [cert,IsCharacter,triplet,denominator,numerator,exponents,minor,vandermonde,chargeBound,Fin.sum_univ_succ,Matrix.cons_val_succ] <;>ring_nf <;>simp [Polynomial.C_ofNat] <;>ring
theorem vector:cert ⟨0,1,0,0⟩ 6 16 := by
  norm_num [cert,IsCharacter,triplet,denominator,numerator,exponents,minor,vandermonde,chargeBound,Fin.sum_univ_succ,Matrix.cons_val_succ] <;>ring_nf <;>simp [Polynomial.C_ofNat] <;>ring
theorem spinor:cert ⟨1,0,1,0⟩ 15 26 := by
  norm_num [cert,IsCharacter,triplet,denominator,numerator,exponents,minor,vandermonde,chargeBound,Fin.sum_univ_succ,Matrix.cons_val_succ] <;>ring_nf <;>simp [Polynomial.C_ofNat] <;>ring
theorem scalar:cert ⟨2,0,0,0⟩ 10 15 := by
  norm_num [cert,IsCharacter,triplet,denominator,numerator,exponents,minor,vandermonde,chargeBound,Fin.sum_univ_succ,Matrix.cons_val_succ] <;>ring_nf <;>simp [Polynomial.C_ofNat] <;>ring
theorem pseudoscalar:cert ⟨0,0,2,0⟩ 10 15 := by
  norm_num [cert,IsCharacter,triplet,denominator,numerator,exponents,minor,vandermonde,chargeBound,Fin.sum_univ_succ,Matrix.cons_val_succ] <;>ring_nf <;>simp [Polynomial.C_ofNat] <;>ring
theorem add (k:ℕ) (p q:P) (v:ℤ):retained k (p+q) v=retained k p v+retained k q v := by
  let f (i:ℕ) (a:ℚ):=if (k:ℤ)∣(i:ℤ)-v then a else 0
  change (p+q).sum f=p.sum f+q.sum f
  apply Polynomial.sum_add_index
  · intro i;simp [f]
  · intro i a b;dsimp [f];split_ifs <;>simp
theorem atom (k:ℕ) (j:ℕ) (q:ℚ) (v:ℤ):
    retained k (C q*X^j) v=if (k:ℤ)∣(j:ℤ)-v then q else 0 := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  change (Polynomial.monomial j q:P).sum _=_
  exact Polynomial.sum_monomial_index q _ (by simp)
theorem pure (k:ℕ) (a:ℚ) (v:ℤ):retained k (C a) v=if (k:ℤ)∣-v then a else 0:=by simpa using atom k 0 a v
theorem project (k:ℕ) (a b:ℚ):
    retained k (triplet a b) 2=b+if k∣2 then 2*a else 0 := by
  have E:(k:ℤ)∣2 ↔k∣2:=by exact_mod_cast Iff.rfl
  rw [triplet,add,add,pure,atom,atom];norm_num
  by_cases e:k∣2 <;>simp [E,e] <;>ring
def multiplet (k:ℕ) (f:Bool):ℚ:=∑j:Fin 15,if fermion (table j)=f then (helicities 0 (table j):ℚ)*field k 0 j else 0
theorem graviton (k:ℕ):field k 0 0=1:=by
  change retained k (character vacuum) 0=1
  rw [D4FluxSpinEightAxialWeyl.vacuum_character];simpa using pure k 1 0
theorem spectrum (k:ℕ):
    field k 0 1=6+(if k∣2 then 2 else 0) ∧
    field k 0 3=16+(if k∣2 then 12 else 0) ∧
    field k 0 6=26+(if k∣2 then 30 else 0) ∧
    field k 0 10=15+(if k∣2 then 20 else 0) ∧
    field k 0 11=15+(if k∣2 then 20 else 0) := by
  have project' (w:Label) (a b:ℚ) (C:cert w a b):retained k (character w) 2=b+if k∣2 then 2*a else 0:=by
    rw [←D4FluxSpinEightAxialWeyl.unique C,project]
  exact ⟨project' _ _ _ gravitino,project' _ _ _ vector,project' _ _ _ spinor,project' _ _ _ scalar,project' _ _ _ pseudoscalar⟩
theorem shortened (k:ℕ) (i:Fin 15) (H:¬allowed 0 (table i)):field k 0 i=0:=by simp [field,H]
theorem totals (k:ℕ) (f:Bool):multiplet k f=if k∣2 then 128 else 64 := by
  rcases spectrum k with ⟨G,V,F,S,T⟩
  have Z (i:Fin 15) (h:¬allowed 0 (table i)):field k 0 i=0:=shortened k i h
  cases f <;>by_cases K:k∣2 <;>
    norm_num [multiplet,Fin.sum_univ_succ,table,fermion,helicities,Matrix.cons_val_succ,G,V,F,S,T,graviton,K,Z,
      allowed] at *
end AdS4CFT3.D4FluxMasslessSupergravityOrbifold
#print axioms AdS4CFT3.D4FluxMasslessSupergravityOrbifold.spectrum
#print axioms AdS4CFT3.D4FluxMasslessSupergravityOrbifold.totals
