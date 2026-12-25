import AdS4CFT3.DibaryonOpenWords
import AdS4CFT3.ProjectiveRealForm
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
/-! A linear lift of every (j+1,j) flavor polynomial to fully
slot-symmetrized, alternating gauge-covariant words of length 2j+1
in three unrestricted ABJM matrices and their actual adjoints. -/
noncomputable section
namespace AdS4CFT3.DibaryonWordLift
open ProjectiveBiform ProjectiveBochner ProjectiveRealForm DibaryonOpenWords MvPolynomial Complex
open ABJM (ColorMatrix UN)
open scoped BigOperators ComplexConjugate
abbrev Flavor:=Fin 3
abbrev Ex:=(MixedIndex 2)→₀ℕ
def left (e:Ex):Flavor→₀ℕ:=(splitExponent 2 e).1
def right (e:Ex):Flavor→₀ℕ:=(splitExponent 2 e).2
theorem grade (j:ℕ) (e:Ex) (h:Finsupp.weight (biWeight 2) e=(j+1,j)):
    (left e).degree=j+1 ∧ (right e).degree=j:=by rw [biWeight_eq] at h;exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
def slots {m:ℕ} (o:Flavor→₀ℕ) (h:o.degree=m):Fin m≃Σi:Flavor,Fin (o i):=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_sigma];simp only [Fintype.card_fin];exact h.symm.trans (Finsupp.degree_eq_sum o))
theorem products {m:ℕ} (o:Flavor→₀ℕ) (h:o.degree=m) (x:Flavor→ℂ):
    (∏i:Fin m,x (slots o h i).1)=∏i,x i^(o i):=by
  rw [(slots o h).prod_comp (fun i=>x i.1),Fintype.prod_sigma];simp
def mon {N:ℕ} (j:ℕ) (Yf:Y N) (e:Ex):ColorMatrix N:=
  if h:Finsupp.weight (biWeight 2) e=(j+1,j) then
    symm j (fun i=>Yf (slots (left e) (grade j e h).1 i).1)
           (fun i=>Yf (slots (right e) (grade j e h).2 i).1)
  else 0
def liftWord {N:ℕ} (j:ℕ) (Yf:Y N):MixedPolynomial 2→ₗ[ℂ]ColorMatrix N:=
  (MvPolynomial.basisMonomials (MixedIndex 2) ℂ).constr ℂ (mon j Yf)
theorem mono {N:ℕ} (j:ℕ) (Yf:Y N) (e:Ex) (c:ℂ):liftWord j Yf (monomial e c)=c • mon j Yf e:=by
  have m:monomial e c=c • (basisMonomials (MixedIndex 2) ℂ e):=by rw [coe_basisMonomials,smul_monomial];simp
  rw [m,map_smul,liftWord,Module.Basis.constr_basis]
def cart (e:Ex) (x:Flavor→ℂ):ℂ:=(∏i,x i^(left e i))*(∏i,conj (x i)^(right e i))
theorem value (e:Ex) (c:ℂ) (x:Flavor→ℂ):
    mixedEval 2 x (monomial e c)=c*cart e x:=by
  rw [mixedEval,eval_monomial,Finsupp.prod_fintype e (fun k m=>Sum.elim x (fun i=>star (x i)) k^m) (fun k=>pow_zero _),Fintype.prod_sum_type];rfl
theorem mon_scalar (N j:ℕ) (x:Flavor→ℂ) (e:Ex) (h:Finsupp.weight (biWeight 2) e=(j+1,j)):
    mon j (fun i=>scalar (N:=N) (x i)) e=scalar (cart e x):=by
  rw [mon,dif_pos h,sym_scalar,products,products (right e) _ (fun i=>conj (x i))];rfl
theorem mon_gauge {N:ℕ} (u:UN N×UN N) (j:ℕ) (Yf:Y N) (e:Ex):
    mon j (fun i=>gauge u (Yf i)) e=gauge u (mon j Yf e):=by unfold mon;split <;> simp [sym_gauge]
theorem mon_scale {N:ℕ} (r:ℂ) (j:ℕ) (Yf:Y N) (e:Ex):
    mon j (fun i=>r • Yf i) e=(r^(j+1)*conj r^j) • mon j Yf e:=by unfold mon;split <;> simp [sym_scale]
theorem scalar_restriction (N j:ℕ) (x:Flavor→ℂ) {P:MixedPolynomial 2} (h:P∈biSpace 2 (j+1) j):
    liftWord j (fun i=>scalar (N:=N) (x i)) P=scalar (mixedEval 2 x P):=by
  change IsWeightedHomogeneous (biWeight 2) P (j+1,j) at h
  induction h using IsWeightedHomogeneous.induction_on with
  | zero=>simp [mixedEval,scalar]
  | add P Q _ _ A B=>rw [map_add,A,B];simp [mixedEval,scalar,add_smul]
  | monomial e c he=>rw [mono,mon_scalar N j x e he,value];simp [scalar,smul_smul]
theorem gauge_covariant {N:ℕ} (u:UN N×UN N) (j:ℕ) (Yf:Y N) (P:MixedPolynomial 2):
    liftWord j (fun i=>gauge u (Yf i)) P=gauge u (liftWord j Yf P):=by
  induction P using MvPolynomial.induction_on' with
  | monomial e c=>rw [mono,mono,mon_gauge,map_smul]
  | add p q h g=>rw [map_add,map_add,map_add,h,g]
theorem weight {N:ℕ} (r:ℂ) (j:ℕ) (Yf:Y N) (P:MixedPolynomial 2):
    liftWord j (fun i=>r • Yf i) P=(r^(j+1)*conj r^j) • liftWord j Yf P:=by
  induction P using MvPolynomial.induction_on' with
  | monomial e c=>rw [mono,mono,mon_scale,smul_comm]
  | add p q h g=>rw [map_add,map_add,smul_add,h,g]
end AdS4CFT3.DibaryonWordLift
#print axioms AdS4CFT3.DibaryonWordLift.scalar_restriction
#print axioms AdS4CFT3.DibaryonWordLift.gauge_covariant
#print axioms AdS4CFT3.DibaryonWordLift.weight
