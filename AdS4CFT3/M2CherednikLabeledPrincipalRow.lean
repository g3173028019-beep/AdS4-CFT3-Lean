import AdS4CFT3.M2CherednikOrbitJets
import AdS4CFT3.M2CherednikNormalWords
/-! # Isolating one permutation channel of the actual finite-N principal symbol
Probe f(x)D^βw on S^d times a polynomial supported on a chosen orbit
label. All lower differential orders vanish at the prescribed basepoint;
all other permutation labels vanish independently. The remainder is an
ordinary polynomial in freely prescribed momentum coordinates. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (relabel)
variable {N:ℕ}

def principalSlice (A:Coefficients N)(g:Group N)(d:ℕ)(x:Position N):State N:=
  ∑u∈A.support,if u.1=g ∧ height u.2=d then
    MvPolynomial.monomial u.2 (MvPolynomial.eval x (A u)) else 0

theorem single_label_probe (c:ℂ)(x y:Position N)(regular:Function.Injective x)
    (S:State N)(s:S.IsSymmetric)(base:MvPolynomial.eval x S=0)
    (grad:∀i,MvPolynomial.eval x (pderiv i S)=y i)(d:ℕ)(g:Group N)(u:Label N)
    (maxOrder:height u.2≤d):
    MvPolynomial.eval x (momenta c (colorList u.2)
      (relabel u.1 (S^d*orbitWindow x (x∘g))))=
      if u.1=g ∧ height u.2=d then (d.factorial:ℂ)*((colorList u.2).map y).prod else 0:=by
  rw [map_mul,map_pow,show relabel u.1 S=S from s u.1]
  have stamp:MvPolynomial.eval x (relabel u.1 (orbitWindow x (x∘g)))=if u.1=g then 1 else 0:=by
    rw [relabel,MvPolynomial.eval_rename,labeled_orbit_delta x regular]
  by_cases top:height u.2=d
  · have h:=top_jet_evaluation c S (relabel u.1 (orbitWindow x (x∘g))) s (colorList u.2) x base
    have len:(colorList u.2).length=d:=top
    rw [len,gradient_product_at _ _ _ _ grad,stamp] at h
    rw [h];by_cases label:u.1=g <;>simp [top,label]
  · have small:(colorList u.2).length<d:=lt_of_le_of_ne maxOrder top
    rw [lower_jet_vanishes c S _ s _ d small x base,if_neg (fun e=>top e.2)]

/-- Exact test function, not a stationary-phase or symbol approximation. -/
theorem isolate_principal_row (c:ℂ)(A:Coefficients N)(d:ℕ)
    (bound:∀u∈A.support,height u.2≤d)(g:Group N)(x y:Position N)(regular:Function.Injective x):
    ∃F:State N,MvPolynomial.eval x (normalAction N c A F)=
      (d.factorial:ℂ)*MvPolynomial.eval y (principalSlice A g d x):=by
  have compat:clusterCompatible x y:=fun i j e=>congrArg y (regular e)
  obtain ⟨S,s,base,grad⟩:=(complete_cluster_jet x y).mpr compat
  refine ⟨S^d*orbitWindow x (x∘g),?_⟩
  rw [action_expanded,map_sum,principalSlice,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro u hu
  rw [map_mul,single_label_probe c x y regular S s base grad d g u (bound u hu)]
  by_cases active:u.1=g ∧ height u.2=d
  · rw [if_pos active,if_pos active,eval_multiword];ring
  · rw [if_neg active,if_neg active,map_zero,mul_zero,mul_zero]

theorem read_principal_coefficient (A:Coefficients N)(g:Group N)(b:Exponent N)(x:Position N)
    (inside:(g,b)∈A.support):
    (principalSlice A g (height b) x).coeff b=MvPolynomial.eval x (A (g,b)):=by
  rw [principalSlice,MvPolynomial.coeff_sum,Finset.sum_eq_single (g,b)]
  · simp [MvPolynomial.coeff_monomial]
  · intro u _ ne
    by_cases active:u.1=g ∧ height u.2=height b
    · have diff:u.2≠b:=fun e=>ne (Prod.ext active.1 e)
      simp [active,MvPolynomial.coeff_monomial,diff,Ne.symm diff]
    · simp [active]
  · exact fun e=>False.elim (e inside)

#print axioms isolate_principal_row
end AdS4CFT3.M2CherednikPBW
