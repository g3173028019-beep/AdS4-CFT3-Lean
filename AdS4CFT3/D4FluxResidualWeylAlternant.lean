import AdS4CFT3.D4FluxIndexHaarProjection
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Vandermonde

/-! # Fourier orthogonality of Weyl alternants in the ordinary-index Haar measure

A determinant of compact color characters for one U(n) block is
expanded without dividing by a potentially vanishing Vandermonde.
The actual product-circle integral of two alternants is n! times
a Kronecker delta on the dominant regular weights. This includes
all integral determinant twists and is the orthogonality behind
the residual Weyl factor, not a numerical constant-term test. -/
noncomputable section
namespace AdS4CFT3.D4FluxResidualWeylAlternant
open MeasureTheory
open scoped ComplexConjugate
open D4FluxIndexHaarProjection (Holonomy Weight character mean probability char_add)
abbrev Perm (n:ℕ):=Equiv.Perm (Fin n)
abbrev Cartan (n:ℕ):=Holonomy (Fin n)
abbrev Charge (n:ℕ):=Weight (Fin n)
def sgn {n:ℕ} (p:Perm n):ℂ:=((Equiv.Perm.sign p:ℤ):ℂ)
def permute {n:ℕ} (c:Charge n) (p:Perm n):Charge n:=c ∘ p
def alt {n:ℕ} (c:Charge n) (x:Cartan n):ℂ:=∑p:Perm n,sgn p*character (permute c p) x
theorem real_sign {n:ℕ} (p:Perm n):conj (sgn p)=sgn p := by simp [sgn]
theorem sign_square {n:ℕ} (p:Perm n):sgn p*sgn p=1 := by
  simp [sgn,←Int.cast_mul]
theorem subtract {n:ℕ} (a b:Charge n) (x:Cartan n):
    character (a-b) x=character a x*conj (character b x) := by
  simp only [character,Pi.sub_apply,AddCircle.fourier_sub,map_prod,Finset.prod_mul_distrib]
theorem matrix {n:ℕ} (c:Charge n) (x:Cartan n):
    alt c x=(Matrix.of (fun i j:Fin n=>RankOneBF.ch (c i) (x j))).det := by
  simp only [Matrix.det_apply',Matrix.of_apply,alt,sgn,character,permute,Function.comp_apply]
theorem amp {n:ℕ} (a b:Charge n) (x:Cartan n):
    alt a x*conj (alt b x)=
      ∑u:Perm n×Perm n,(sgn u.1*sgn u.2)*character (permute a u.1-permute b u.2) x := by
  simp only [alt,Fintype.sum_prod_type,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul,real_sign,subtract]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro p _;apply Finset.sum_congr rfl;intro t _;ring
theorem average {n:ℕ} (a b:Charge n):
    (∫x,alt a x*conj (alt b x) ∂probability (Fin n))=
      ∑p:Perm n,∑r:Perm n,if permute a p=permute b r then sgn p*sgn r else 0 := by
  simp_rw [amp];rw [D4FluxIndexHaarProjection.finite_terms]
  simp only [Fintype.sum_prod_type,sub_eq_zero]
theorem distinguish {n:ℕ} (a b:Charge n) (A:StrictMono a) (B:StrictMono b) (p r:Perm n):
    permute a p=permute b r ↔ a=b ∧ p=r := by
  constructor
  · intro H
    let e:Perm n:=p.symm.trans r
    have eq:a=b ∘ e:=by
      funext i;simpa [e,permute] using congrFun H (p.symm i)
    have M:Monotone (b ∘ e):=eq ▸ A.monotone
    have ab:a=b:=eq.trans (Tuple.unique_monotone (σ:=e) (τ:=1) M B.monotone)
    subst b;refine ⟨rfl,?_⟩;apply Equiv.ext;intro i;exact A.injective (congrFun H i)
  · rintro ⟨rfl,rfl⟩;rfl
theorem orthogonality {n:ℕ} (a b:Charge n) (A:StrictMono a) (B:StrictMono b):
    (∫x,alt a x*conj (alt b x) ∂probability (Fin n))=if a=b then (n.factorial:ℂ) else 0 := by
  classical
  rw [average];simp_rw [distinguish a b A B]
  by_cases e:a=b
  · subst b;simp [sign_square,Fintype.card_perm]
  · simp [e]
def staircase (n:ℕ):Charge n:=fun i=>(i.val:ℤ)
theorem regular (n:ℕ):StrictMono (staircase n):=by intro i j h;unfold staircase;exact_mod_cast (show i.val<j.val from h)
def wave (x:RankOneBF.T):ℂ:=RankOneBF.ch 1 x
theorem powers (m:ℕ) (x:RankOneBF.T):(wave x)^m=RankOneBF.ch (m:ℤ) x:=by
  induction m with
  | zero=>simp [AddCircle.fourier_zero]
  | succ m ih=>rw [pow_succ,ih,Nat.cast_succ,AddCircle.fourier_add];rfl
theorem vacuum {n:ℕ} (x:Cartan n):alt (staircase n) x=(Matrix.vandermonde (fun i=>wave (x i))).det := by
  rw [matrix,←Matrix.det_transpose (Matrix.vandermonde _)]
  congr 1;ext i j;simp [Matrix.transpose_apply,Matrix.vandermonde,staircase,powers]
theorem vacuum_integral (n:ℕ):
    (∫x:Cartan n,(Matrix.vandermonde (fun i=>wave (x i))).det*
      conj ((Matrix.vandermonde (fun i=>wave (x i))).det) ∂probability (Fin n))=(n.factorial:ℂ) := by
  simp_rw [←vacuum];simpa using orthogonality (staircase n) (staircase n) (regular n) (regular n)
end AdS4CFT3.D4FluxResidualWeylAlternant
#print axioms AdS4CFT3.D4FluxResidualWeylAlternant.orthogonality
#print axioms AdS4CFT3.D4FluxResidualWeylAlternant.vacuum_integral
