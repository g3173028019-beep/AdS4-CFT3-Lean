import AdS4CFT3.D4FluxAnyRankDiagonalWeights
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Finite-N Weyl bound on the full microscopic two-flavor dressing space

After diagonal restriction the color i has a binary flavor occupation
uᵢ=0,…,p. Its companion occupation is fixed to p−uᵢ. We derive the
wavefunction-space injection into functions of unordered occupations
from color covariance, without assuming commuting matrices or
requiring a factorized matrix ansatz. This yields the bound
dim≤(n+p choose n) for the actual space of two-matrix polynomials. -/
noncomputable section
namespace AdS4CFT3.D4FluxAnyRankWeylCoefficientSpace
open MvPolynomial Matrix Complex
open ABJM (forgetOrdering forgetOrdering_eq_iff forgetOrdering_surjective)
open D4FluxTwoFlavorColorLaw (P val law)
open D4FluxAnyRankDiagonalWeights (Labels DP restrict faithful deg color_content simultaneous_weyl)
def space (n p:ℕ):Submodule ℂ (P n) where
  carrier:={F|law p F}
  zero_mem':=by intro U V A B;simp [val]
  add_mem':=by intro F G f g U V A B;simpa [val,map_add,mul_add] using congrArg₂ (·+·) (f U V A B) (g U V A B)
  smul_mem':=by
    intro a F f U V A B;change val (a•F) _ _=_*val (a•F) A B
    simp only [val,smul_eq_C_mul,map_mul,eval_C];change a*val F _ _=_*(a*val F A B);rw [f U V A B];ring
abbrev Occup (n p:ℕ):=Fin n→Fin (p+1)
abbrev States (n p:ℕ):=Sym (Fin (p+1)) n
def ex {n p:ℕ} (u:Occup n p):Labels n→₀ℕ:=
  Finsupp.equivFunOnFinite.symm (fun a=>if a.1 then (u a.2).val else p-(u a.2).val)
def valid {n:ℕ} (p:ℕ) (e:Labels n→₀ℕ):Prop:=∀i,deg e i=p
theorem support_iff {n p:ℕ} (e:Labels n→₀ℕ):valid p e ↔ ∃u:Occup n p,e=ex u := by
  constructor
  · intro v
    have d (i:Fin n):e (false,i)+e (true,i)=p:=v i
    let u:Occup n p:=fun i=>⟨e (true,i),by have q:=d i;omega⟩
    refine ⟨u,?_⟩;ext a;rcases a with ⟨b,i⟩
    cases b <;>simp [ex,u] <;>have q:=d i <;>omega
  · rintro ⟨u,rfl⟩ i;change deg (ex u) i=p
    simp [ex,deg];have q:=(u i).isLt;omega
def lab {n:ℕ} (σ:Equiv.Perm (Fin n)):Equiv.Perm (Labels n):=(Equiv.refl _).prodCongr σ
theorem rename_eq {n p:ℕ} {F:P n} (H:law p F) (σ:Equiv.Perm (Fin n)):
    rename (lab σ) (restrict F)=restrict F := by
  apply MvPolynomial.funext;intro x;rw [eval_rename];exact simultaneous_weyl H σ x
theorem perm_coeff {n p:ℕ} {F:P n} (H:law p F) (u:Occup n p) (σ:Equiv.Perm (Fin n)):
    (restrict F).coeff (ex (u∘σ))=(restrict F).coeff (ex u) := by
  have exeq:ex (u∘σ)=Finsupp.equivMapDomain (lab σ.symm) (ex u):=by
    ext a;rcases a with ⟨b,i⟩;simp [ex,lab,Finsupp.equivMapDomain_apply]
  rw [exeq,Finsupp.equivMapDomain_eq_mapDomain]
  have C:=MvPolynomial.coeff_rename_mapDomain _ (lab σ.symm).injective (restrict F) (ex u)
  rw [rename_eq H] at C
  exact C
def representative {n p:ℕ} (s:States n p):Occup n p:=(forgetOrdering_surjective (Fin (p+1)) n s).choose
theorem ordered_rep {n p:ℕ} (s:States n p):forgetOrdering (representative s)=s:=
  (forgetOrdering_surjective (Fin (p+1)) n s).choose_spec
def amp {n p:ℕ} (F:space n p) (s:States n p):ℂ:=(restrict F.val).coeff (ex (representative s))
theorem value {n p:ℕ} (F:space n p) (u:Occup n p):
    amp F (forgetOrdering u)=(restrict F.val).coeff (ex u) := by
  let v:=representative (forgetOrdering u)
  obtain ⟨σ,h⟩:=(forgetOrdering_eq_iff v u).mp (ordered_rep (forgetOrdering u))
  have e:v=u∘σ:=funext h
  change (restrict F.val).coeff (ex v)=_;rw [e,perm_coeff F.property]
def transform (n p:ℕ):space n p→ₗ[ℂ](States n p→ℂ) where
  toFun:=amp
  map_add' F G:=by funext s;change (restrict (F.val+G.val)).coeff _=_;simp [amp,restrict]
  map_smul' a F:=by
    funext s;change (restrict (a•F.val)).coeff _=_
    simp [amp,restrict,MvPolynomial.smul_eq_C_mul,MvPolynomial.coeff_C_mul]
theorem injective (n p:ℕ):Function.Injective (transform n p):=by
  intro F G e;apply Subtype.ext;apply faithful F.property G.property;apply MvPolynomial.ext;intro d
  by_cases ok:valid p d
  · obtain ⟨u,rfl⟩:=(support_iff d).mp ok
    have eq:=congrFun e (forgetOrdering u);change amp F _=amp G _ at eq;simpa only [value] using eq
  · have z (Q:space n p):(restrict Q.val).coeff d=0:=by
      by_contra nonzero;exact ok (color_content Q.property nonzero)
    rw [z F,z G]
theorem upper (n p:ℕ):Module.finrank ℂ (space n p)≤(n+p).choose n := by
  have bound:=LinearMap.finrank_le_finrank_of_injective (injective n p)
  simpa [Module.finrank_pi_fintype,States,Sym.card_sym_eq_choose,show p+1+n-1=n+p by omega] using bound
end AdS4CFT3.D4FluxAnyRankWeylCoefficientSpace
#print axioms AdS4CFT3.D4FluxAnyRankWeylCoefficientSpace.upper
