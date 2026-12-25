import AdS4CFT3.D4FluxAnyRankResidualWeylIntegral
import AdS4CFT3.D4FluxAbelianFirstIndexCharacter
import Mathlib.Data.Sym.Card

/-! # Ground and first impurity integrands of an occupied U(n)×U(n) stack

A bosonic state of fixed degree is an unordered multiset of genuine
two-flavor (i,j) field entries. A reverse scalar or a forward
fermion supplies one distinguished tile with the physically opposite
SU(2) flavor variable. The number of ordinary positive scalars is
fixed by the color-center CS trace. All residual roots and both
Weyl denominators are retained by the actual finite Haar projection.
This gives an exact finite expression also at repeated nonzero
flux, without pretending an impurity behaves like a distinct brane. -/
noncomputable section
namespace AdS4CFT3.D4FluxRepeatedBlockIndexedLetters
open D4FluxIndexHaarProjection (Weight Holonomy character char_add char_zero edge)
open D4FluxAnyRankResidualWeylIntegral (Color Root net sign projection constantTerm integral)
open D4FluxAbelianFirstIndexCharacter (vector)
abbrev Tile (n:ℕ):=Fin n×Fin n×Bool
abbrev Bose (n d:ℕ):=Sym (Tile n) d
def flow {n:ℕ} (x:Tile n):Weight (Color n):=edge (true,x.2.1) (false,x.1) 1
def total {n:ℕ} (M:Multiset (Tile n)):Weight (Color n):=(M.map flow).sum
def flavor {n:ℕ} (r:ℂ) (M:Multiset (Tile n)):ℂ:=(M.map (fun x=>vector r x.2.2)).prod
def bare (n p:ℕ):Weight (Color n):=fun x=>if x.1 then -(p:ℤ) else p
def evaluated {n:ℕ} (r:ℂ) (M:Multiset (Tile n)) (x:Holonomy (Color n)):ℂ:=
  (M.map (fun t=>vector r t.2.2*character (flow t) x)).prod
theorem matter_product {n:ℕ} (r:ℂ) (M:Multiset (Tile n)) (x:Holonomy (Color n)):
    evaluated r M x=flavor r M*character (total M) x := by
  induction M using Multiset.induction with
  | empty=>simp [evaluated,flavor,total,char_zero]
  | cons a M ih=>simp only [evaluated,flavor,total,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,char_add] at ih ⊢;rw [ih];ring
abbrev G (n p:ℕ):=Bose n (n*p)
abbrev Boson (n p:ℕ):=Bose n (n*p+1)×Tile n
abbrev Fermion (n p:ℕ):=({u:Unit//0<n*p}×Bose n (n*p-1))×Tile n
abbrev First (n p:ℕ):=Boson n p⊕Fermion n p
def groundQ {n p:ℕ} (w:G n p):Weight (Color n):=bare n p+total w.val
def firstQ {n p:ℕ}:First n p→Weight (Color n)
  | .inl (B,z)=>bare n p+total B.val-flow z
  | .inr ((_,B),z)=>bare n p+total B.val+flow z
def firstA {n p:ℕ} (r s:ℂ):First n p→ℂ
  | .inl (B,z)=>flavor r B.val*vector s z.2.2
  | .inr ((_,B),z)=> -(flavor r B.val*vector s z.2.2)
def ground (n p:ℕ) (r:ℂ):ℂ:=projection (fun w:G n p=>flavor r w.val) groundQ
def first (n p:ℕ) (r s:ℂ):ℂ:=projection (firstA (n:=n) (p:=p) r s) firstQ
theorem projected_ground (n p:ℕ) (r:ℂ):ground n p r=
    ((n.factorial:ℂ)^2)⁻¹*∑z:Finset (Root n)×G n p,
      if net z.1+groundQ z.2=0 then sign z.1*flavor r z.2.val else 0 := integral _ _
theorem projected_first (n p:ℕ) (r s:ℂ):first n p r s=
    ((n.factorial:ℂ)^2)⁻¹*∑z:Finset (Root n)×First n p,
      if net z.1+firstQ z.2=0 then sign z.1*firstA r s z.2 else 0 := integral _ _
end AdS4CFT3.D4FluxRepeatedBlockIndexedLetters
#print axioms AdS4CFT3.D4FluxRepeatedBlockIndexedLetters.projected_first
