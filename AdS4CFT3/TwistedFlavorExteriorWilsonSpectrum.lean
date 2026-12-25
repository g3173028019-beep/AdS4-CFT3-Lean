import AdS4CFT3.TwistedFlavorDoubleCoverSpectralDescent
import Mathlib.RingTheory.Polynomial.Vieta
/-! # Actual exterior Wilson characters separate the entire finite-rank Weyl support
For a diagonal gauge holonomy the antisymmetric character is the sum
of the products indexed by its p-element occupied subsets. Equivalently
it is the sum of its principal p-minors. The two resulting coefficient
lists reconstruct both gauge eigenvalue polynomials; regularity turns
their root sets into true Weyl orbits, without a logarithmic chamber
or a choice of flavor symmetry. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
open Complex Finset Set Polynomial Matrix Abelian Physical DoubleCover

def exterior {N:ℕ}(x:Fin N→ℂ)(p:ℕ):ℂ:=∑s∈(univ:Finset (Fin N)).powersetCard p,∏i∈s,x i
def charPoly {N:ℕ}(x:Fin N→ℂ):Polynomial ℂ:=∏i:Fin N,(X+C (x i))
def minor {N:ℕ}(x:Fin N→ℂ)(s:Finset (Fin N)):ℂ:=
  ((Matrix.diagonal x).submatrix (fun i:↥s=>i.val) (fun i:↥s=>i.val)).det

theorem physical_principal_minor {N:ℕ}(x:Fin N→ℂ)(s:Finset (Fin N)):minor x s=∏i∈s,x i:=by
  have e:(Matrix.diagonal x).submatrix (fun i:↥s=>i.val) (fun i:↥s=>i.val)=Matrix.diagonal (fun i:↥s=>x i.val):=by
    ext i j;by_cases eq:i=j
    · subst j;simp [Matrix.submatrix_apply]
    · have n:i.val≠j.val:=fun h=>eq (Subtype.ext h)
      simp [Matrix.submatrix_apply,Matrix.diagonal_apply,n,eq]
  rw [minor,e,Matrix.det_diagonal];exact Finset.prod_coe_sort _ _
theorem exterior_equals_minor_sum {N:ℕ}(x:Fin N→ℂ)(p:ℕ):
    exterior x p=∑s∈(univ:Finset (Fin N)).powersetCard p,minor x s:=by simp only [exterior,physical_principal_minor]

theorem char_coeff {N j:ℕ}(x:Fin N→ℂ)(hj:j≤N):(charPoly x).coeff j=exterior x (N-j):=by
  simpa only [charPoly,exterior,card_univ,Fintype.card_fin] using
    (Finset.prod_X_add_C_coeff (univ:Finset (Fin N)) x (by simpa using hj))
theorem holonomy_degree {N:ℕ}(x:Fin N→ℂ):(charPoly x).natDegree=N:=by
  unfold charPoly;rw [natDegree_prod_of_monic (h:=fun i _=>monic_X_add_C (x i))]
  simp
theorem determinant_sees_spectrum {N:ℕ}(x:Fin N→ℂ)(u:ℂ):
    (charPoly x).eval (-u)=0 ↔ u∈Set.range x:=by
  simp only [charPoly,Polynomial.eval_prod,eval_add,eval_X,eval_C,Finset.prod_eq_zero_iff,mem_univ,true_and,Set.mem_range]
  constructor
  · rintro ⟨i,_,h⟩;exact ⟨i,by linear_combination h⟩
  · rintro ⟨i,h⟩;exact ⟨i,mem_univ _,by linear_combination h⟩

theorem permutes_coefficients {N:ℕ}(x:Fin N→ℂ)(g:Equiv.Perm (Fin N))(p:Fin (N+1)):
    exterior (x∘g) p.val=exterior x p.val:=by
  have perm:charPoly (x∘g)=charPoly x:=Equiv.prod_comp g (fun i=>X+C (x i))
  have rank:p.val≤N:=by omega
  have d:=congrArg (fun P:Polynomial ℂ=>P.coeff (N-p.val)) perm
  simp only [char_coeff _ (Nat.sub_le _ _),Nat.sub_sub_self rank] at d;exact d

theorem reconstruct_node {N:ℕ}{x y:Fin N→ℂ}(all:∀p:Fin (N+1),exterior x p.val=exterior y p.val):
    charPoly x=charPoly y ∧ Set.range x=Set.range y:=by
  have eq:charPoly x=charPoly y:=by
    ext j
    by_cases h:j≤N
    · rw [char_coeff _ h,char_coeff _ h];exact all ⟨N-j,by omega⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [holonomy_degree];omega),
        coeff_eq_zero_of_natDegree_lt (p:=charPoly y) (by rw [holonomy_degree];omega)]
  exact ⟨eq,Set.ext (fun u=>by rw [←determinant_sees_spectrum,←determinant_sees_spectrum,eq])⟩

def exteriorAt {N:ℕ}(z:Point N)(label:Cartan (N+1)):ℂ:=match label with
  | .inl p=>exterior (z∘low) p.val
  | .inr p=>exterior (z∘high) p.val
theorem actual_weyl_character {N:ℕ}(z:Point N)(g:Weyl N)(label:Cartan (N+1)):
    exteriorAt (act g z) label=exteriorAt z label:=by
  cases label with
  | inl p=>exact permutes_coefficients (z∘low) g.1 p
  | inr p=>exact permutes_coefficients (z∘high) g.2 p

/-- Both nodes and all exterior powers, evaluated on a genuine Weyl
orbit. Includes p=0 as the trivial insertion and p=N as determinant. -/
def coordinates {N k:ℕ}{τ:ℂ}{Y:Four}(q:Orbit N k τ Y):Cartan (N+1)→ℂ:=exteriorAt (rep q)
theorem actual_characters_separate {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    Function.Injective (coordinates (N:=N) (k:=k) (τ:=τ) (Y:=Y)):=by
  intro p q eq
  have lo:=reconstruct_node (x:=rep p∘low) (y:=rep q∘low) (fun i=>congrFun eq (low i))
  have hi:=reconstruct_node (x:=rep p∘high) (y:=rep q∘high) (fun i=>congrFun eq (high i))
  have real:=true_domain hk yn (rep_spec q).1 (rep_spec q).2.1
  apply Subtype.ext
  exact (rep_spec p).2.2.trans ((support_from_actual_spectra real.2.2.1 lo.2 hi.2).trans (rep_spec q).2.2.symm)

#print axioms exterior_equals_minor_sum
#print axioms actual_characters_separate
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
