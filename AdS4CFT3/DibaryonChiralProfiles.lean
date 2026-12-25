import AdS4CFT3.DibaryonChiralRing
import AdS4CFT3.DibaryonVacuumWords
/-! The holomorphic A₂–(B₁,B₂) subsector of the wrapped D4 normal
harmonics. Here B variables correspond to anti-holomorphic *Y*
components, but are holomorphic chiral-superfield letters in the chosen
N=2 complex structure. The normal profiles are genuine trace-free modes. -/
noncomputable section
namespace AdS4CFT3.DibaryonChiralProfiles
open MvPolynomial Complex ProjectiveBiform ProjectiveBochner DibaryonExcitedMatch
open scoped BigOperators ComplexConjugate
abbrev Idx:=MixedIndex 2
def expn (a b:ℕ):Idx→₀ℕ:=Finsupp.single (.inl 0) (a+b+1)+Finsupp.single (.inr 1) a+Finsupp.single (.inr 2) b
def profile (a b:ℕ):MixedPolynomial 2:=X (.inl 0)^(a+b+1)*X (.inr 1)^a*X (.inr 2)^b
theorem mono (a b:ℕ):profile a b=monomial (expn a b) 1:=by simp [profile,expn,X_pow_eq_monomial,monomial_mul]
theorem bidegree (a b:ℕ):profile a b∈biSpace 2 (a+b+1) (a+b):=by
  have U:= (((isWeightedHomogeneous_X ℂ (biWeight 2) (.inl 0)).pow (a+b+1)).mul ((isWeightedHomogeneous_X ℂ (biWeight 2) (.inr 1)).pow a)).mul
      ((isWeightedHomogeneous_X ℂ (biWeight 2) (.inr 2)).pow b)
  change IsWeightedHomogeneous (biWeight 2) _ _;simpa [profile,biWeight,Prod.mk_add_mk] using U
theorem grade (a b:ℕ):Finsupp.weight (biWeight 2) (expn a b)=(a+b+1,a+b):=by
  have H:=bidegree a b;rw [mono] at H
  have M:expn a b∈(monomial (expn a b) (1:ℂ)).support:=by simp
  exact H (MvPolynomial.mem_support_iff.mp M)
theorem traceless (a b:ℕ):mixedTrace 2 (profile a b)=0:=by
  rw [mixedTrace_apply];apply Finset.sum_eq_zero;intro i _
  have h (k:Fin 3) (ne:k≠0):pderiv (.inl k) (profile a b)=0:=by
    simp [profile,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,ne,ne.symm]
  by_cases z:i=0
  · subst i;have m:pderiv (.inr (0:Fin 3)) (profile a b)=0:=by simp [profile,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply]
    rw [m,map_zero]
  · rw [pderiv_comm,h i z,map_zero]
def mode (a b:ℕ):Harm (a+b):=⟨⟨profile a b,bidegree a b⟩,traceless a b⟩
theorem value (a b:ℕ) (x:Fin 3→ℂ):mixedEval 2 x (profile a b)=
    x 0^(a+b+1)*conj (x 1)^a*conj (x 2)^b:=by simp [mixedEval,profile]
theorem restriction (N a b:ℕ) (x:ℂ):
    boundary N (a+b) (mode a b) (sample N ![1,conj x,1])=N*x^a:=by
  rw [DibaryonExcitedMatch.restriction];change _*mixedEval 2 _ (profile a b)=_;rw [value];simp
/-- Equality on the affine test line, sufficient to separate every
protected flavor-occupation class of this fixed degree. -/
theorem same_test (N a b:ℕ) (x:ℂ):
    boundary N (a+b) (mode a b) (sample N ![1,conj x,1])=
      DibaryonChiralRing.atPoint ![1,x,1,1] (DibaryonChiralRing.operator N a b):=by
  rw [restriction,DibaryonChiralRing.one_curve]
theorem spacetime (a b:ℕ) (τ:ℝ) (t p:ToricGram.Vec 2) (ht:ProjectiveLandauWaves.Regular t):
    DibaryonSpacetimeModes.charged (DibaryonSpacetimeModes.mode (a+b:ℝ) (evaluate 2 (profile a b))) τ t p=0:=by
  have H:=(DibaryonSpacetimeModes.charged_branches (a+b) (mode a b) τ t p ht).1
  simpa only [Nat.cast_add,mode] using H
end AdS4CFT3.DibaryonChiralProfiles
#print axioms AdS4CFT3.DibaryonChiralProfiles.traceless
#print axioms AdS4CFT3.DibaryonChiralProfiles.same_test
#print axioms AdS4CFT3.DibaryonChiralProfiles.spacetime
