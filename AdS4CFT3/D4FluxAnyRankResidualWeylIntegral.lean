import AdS4CFT3.D4FluxIndexHaarProjection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The true two-node residual Weyl projection at arbitrary multiplicity

All ordered roots at each equal-flux U(n) factor appear once in
the physical numerator, with their signs. Expanding this genuine
product together with a finite list of matter monomials and
performing the normalized product-circle integral gives an exact
finite color-constant-term formula. The conventional two unitary
Weyl factors 1/(n!)² are kept explicit. There is no infinite
series interchange or assumption of cancellation before integration. -/
noncomputable section
namespace AdS4CFT3.D4FluxAnyRankResidualWeylIntegral
open MeasureTheory
open D4FluxIndexHaarProjection (Weight Holonomy character probability char_add char_zero edge at_edge finite_terms)
abbrev Color (n:ℕ):=Bool×Fin n
abbrev Root (n:ℕ):={a:Bool×Fin n×Fin n//a.2.1≠a.2.2}
def root {n:ℕ} (a:Root n):Weight (Color n):=edge (a.val.1,a.val.2.1) (a.val.1,a.val.2.2) 1
def net {n:ℕ} (S:Finset (Root n)):Weight (Color n):=∑a∈S,root a
def sign {n:ℕ} (S:Finset (Root n)):ℂ:=(-1:ℂ)^S.card
def density {n:ℕ} (x:Holonomy (Color n)):ℂ:=∏a:Root n,(1-character (root a) x)
theorem product_character {n:ℕ} (S:Finset (Root n)) (x:Holonomy (Color n)):
    ∏a∈S,character (root a) x=character (net S) x := by
  induction S using Finset.induction_on with
  | empty=>simp [net,char_zero]
  | insert a S h ih=>simp only [net,Finset.prod_insert h,Finset.sum_insert h,char_add] at ih ⊢;rw [ih]
theorem signed_density {n:ℕ} (x:Holonomy (Color n)):
    density x=∑S:Finset (Root n),sign S*character (net S) x := by
  unfold density
  simp_rw [sub_eq_add_neg];rw [Finset.prod_one_add]
  simp only [Finset.powerset_univ]
  apply Finset.sum_congr rfl;intro S _
  rw [Finset.prod_neg,product_character];rfl
def integrand {n:ℕ} {J:Type} [Fintype J] (a:J→ℂ) (q:J→Weight (Color n)) (x:Holonomy (Color n)):ℂ:=
  density x*∑j,a j*character (q j) x
theorem expanded {n:ℕ} {J:Type} [Fintype J] (a:J→ℂ) (q:J→Weight (Color n)) (x:Holonomy (Color n)):
    integrand a q x=∑z:Finset (Root n)×J,sign z.1*a z.2*character (net z.1+q z.2) x := by
  rw [integrand,signed_density,Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro S _;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;rw [char_add];ring
def projection {n:ℕ} {J:Type} [Fintype J] (a:J→ℂ) (q:J→Weight (Color n)):ℂ:=
  (((n.factorial:ℂ)^2)⁻¹)*(∫x,integrand a q x ∂probability (Color n))
def constantTerm {n:ℕ} {J:Type} [Fintype J] (a:J→ℂ) (q:J→Weight (Color n)):ℂ:=
  (((n.factorial:ℂ)^2)⁻¹)*
  ∑z:Finset (Root n)×J,if net z.1+q z.2=0 then sign z.1*a z.2 else 0
theorem integral {n:ℕ} {J:Type} [Fintype J] (a:J→ℂ) (q:J→Weight (Color n)):
    projection a q=constantTerm a q := by
  unfold projection constantTerm;simp_rw [expanded]
  rw [finite_terms Finset.univ (fun z:Finset (Root n)×J=>net z.1+q z.2) (fun z=>sign z.1*a z.2)]
end AdS4CFT3.D4FluxAnyRankResidualWeylIntegral
#print axioms AdS4CFT3.D4FluxAnyRankResidualWeylIntegral.integral
