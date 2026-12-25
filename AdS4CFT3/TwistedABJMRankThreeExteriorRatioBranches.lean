import AdS4CFT3.TwistedABJMRankThreeReducedRegularity
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! # Finite exact exterior ratio branches for the rank-three square
The exterior ratio r obeys a degree-k scalar equation at
positive integer level. For nonzero topological and chemical
fugacities its full root finite set has at most k members.
Thus the reduced isolated-square problem is genuinely a finite
family of one-variable rational equations, with the physical
matter-regular admissibility tests retained. -/
noncomputable section
open scoped Classical Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset Polynomial

def rankThreeExteriorRatioPolynomial(k:ℕ)(τ:ℂ)(Y:Flavors):ℂ[X]:=
  C (τ^3*(Y 0*Y 1)^k)*X^k-1

theorem rankThreeExteriorRatioPolynomial_degree {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y:Flavors}(ny:∀a,Y a≠0):
    (rankThreeExteriorRatioPolynomial k τ Y).natDegree=k:=by
  have E:τ^3*(Y 0*Y 1)^k≠0:=mul_ne_zero (pow_ne_zero _ nt) (pow_ne_zero _ (mul_ne_zero (ny 0) (ny 1)))
  unfold rankThreeExteriorRatioPolynomial
  have D:(C (τ^3*(Y 0*Y 1)^k)*X^k:ℂ[X]).natDegree=k:=natDegree_C_mul_X_pow _ _ E
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [D,natDegree_one];exact hk),D]

theorem rankThreeExteriorRatioPolynomial_nonzero {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y:Flavors}(ny:∀a,Y a≠0):rankThreeExteriorRatioPolynomial k τ Y≠0:=by
  intro E
  have D:=rankThreeExteriorRatioPolynomial_degree hk nt ny
  rw [E,natDegree_zero] at D
  omega

def rankThreeExteriorRatioBranches(k:ℕ)(τ:ℂ)(Y:Flavors):Finset ℂ:=
  (rankThreeExteriorRatioPolynomial k τ Y).roots.toFinset

theorem rank_three_ratioBranches_mem {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y:Flavors}(ny:∀a,Y a≠0)(r:ℂ):
    r∈rankThreeExteriorRatioBranches k τ Y↔τ^3*(Y 0*Y 1)^k*r^k=1:=by
  rw [rankThreeExteriorRatioBranches,Multiset.mem_toFinset,mem_roots (rankThreeExteriorRatioPolynomial_nonzero hk nt ny)]
  change (rankThreeExteriorRatioPolynomial k τ Y).eval r=0↔_
  simp [rankThreeExteriorRatioPolynomial,sub_eq_zero]

theorem rank_three_ratioBranches_card {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y:Flavors}(ny:∀a,Y a≠0):
    (rankThreeExteriorRatioBranches k τ Y).card≤k:=by
  unfold rankThreeExteriorRatioBranches
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
    (rankThreeExteriorRatioPolynomial_degree hk nt ny))

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem actual_rank_three_finite_regular_ratio_branches
    (L:AlternatingSquareLabels 3){k:ℕ}(hk:0<k)(τ:ℂ)(nt:τ≠0)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ){θ:Angles}(P:principalAngles θ)
    (ξ η:Fin 3→ℂ)(H:L.IsolatedBoundary (phaseFugacity θ) ξ η)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    let Y₀:=phaseFugacity θ
    ∃r∈rankThreeExteriorRatioBranches k τ Y₀,∃z:ℂ,rankThreeAdmissibleRatios Y₀ z r∧
      rankThreeReducedA Y₀ z*rankThreeReducedB k Y₀ z=
        rankThreeReducedC k τ Y₀ z r*rankThreeReducedD k τ Y₀ z r∧
      rankThreeReducedScale k τ Y₀ z r*(rankThreeReducedC k τ Y₀ z r-rankThreeReducedB k Y₀ z)=
        squareFlavorK Y₀*rankThreeReducedB k Y₀ z*(rankThreeReducedA Y₀ z-rankThreeReducedC k τ Y₀ z r):=by
  obtain ⟨z,r,A,T,E,G⟩:=actual_rank_three_regular_ratio_constraints L k τ nt Y x y P ξ η H HY NX NZ B R S
  exact ⟨r,(rank_three_ratioBranches_mem hk nt (phaseFugacity_nonzero θ) r).mpr T,z,A,E,G⟩

#print axioms rank_three_ratioBranches_card
#print axioms actual_rank_three_finite_regular_ratio_branches
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
