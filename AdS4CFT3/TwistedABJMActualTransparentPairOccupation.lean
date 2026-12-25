import AdS4CFT3.TwistedABJMActualTransparentPairSeed
/-! Exact degree obstruction at FIXED k for the original regular
Weyl-distinct spectrum on complementary sources: if the opposite node
consists of m seed colors plus genuine complete ± pairs, every color
in the current node satisfies one nonzero degree k+2m row polynomial.
Consequently no fixed finite seed can grow to infinite rank by adding
transparent antipodal pairs. No claim concerning other mixed sectors. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {J:Type*}[Fintype J][DecidableEq J]

def actualTransparentSeedPolynomial(lo:Bool)(Y:Flavors)(k:ℕ)(σ:ℂ)(w:J→ℂ)(s:Finset J):ℂ[X]:=
  C σ*(X^k*(∏j∈s,actualRingNumerator lo Y (w j)))-(∏j∈s,actualRingDenominator lo Y (w j))

theorem actual_transparent_seed_degree(lo:Bool)(Y:Flavors){k:ℕ}(hk:0<k){σ:ℂ}(ns:σ≠0)(w:J→ℂ)(s:Finset J):
    (actualTransparentSeedPolynomial lo Y k σ w s).natDegree=k+2*s.card:=by
  let A:=∏j∈s,actualRingNumerator lo Y (w j)
  let D:=∏j∈s,actualRingDenominator lo Y (w j)
  have M:A.Monic:=monic_prod_of_monic _ _ fun _ _=>actual_ring_numerator_monic _ _ _
  have dA:A.natDegree=2*s.card:=by
    unfold A;rw [natDegree_prod_of_monic s _ (fun _ _=>actual_ring_numerator_monic _ _ _)];simp [actual_ring_numerator_degree,Nat.mul_comm]
  have dD:D.natDegree=2*s.card:=by
    unfold D;rw [natDegree_prod_of_monic s _ (fun _ _=>actual_ring_denominator_monic _ _ _)];simp [actual_ring_denominator_degree,Nat.mul_comm]
  have E:(C σ*((X:ℂ[X])^k*A)).natDegree=k+2*s.card:=by
    rw [natDegree_C_mul ns,Monic.natDegree_mul (monic_X_pow _) M,natDegree_X_pow,dA]
  change (C σ*((X:ℂ[X])^k*A)-D).natDegree=_
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [dD,E];omega),E]

theorem actual_transparent_seed_polynomial_root (lo:Bool){p q:ℂ}(hp:p≠0)(hq:q≠0)(a:ℂ)(na:a≠0)
    (w:J→ℂ)(nw:∀j,w j≠0)(s:ActualTransparentPairInventory w)(k:ℕ)(σ:ℂ)
    (R:∀j,regular (halfTurnFlavor p q) (actualRingRatio lo a (w j)))
    (E:σ*(a^k*∏j:J,actualRingMatter lo (halfTurnFlavor p q) a (w j))=1):
    (actualTransparentSeedPolynomial lo (halfTurnFlavor p q) k σ w s.seed).eval a=0:=by
  let Y:=halfTurnFlavor p q
  have ny:=half_turn_flavor_nonzero hp hq
  have B:=half_turn_flavor_balanced hp hq
  have F:=actual_transparent_seed_matter_product lo hp hq a w s R
  rw [F] at E
  let n(j:J):ℂ:=(actualRingNumerator lo Y (w j)).eval a
  let d(j:J):ℂ:=(actualRingDenominator lo Y (w j)).eval a
  have M(j:J):actualRingMatter lo Y a (w j)=n j/d j:=(actual_ring_matter_eval lo Y ny B a (w j) na (nw j)).symm
  have D:(∏j∈s.seed,d j)≠0:=prod_ne_zero_iff.mpr fun j _=>actual_ring_matter_den_nonzero lo Y ny B a (w j) na (nw j) (R j)
  change σ*(a^k*∏j∈s.seed,actualRingMatter lo Y a (w j))=1 at E
  simp_rw [M] at E
  rw [prod_div_distrib] at E
  field_simp [D] at E
  simp only [actualTransparentSeedPolynomial,eval_sub,eval_mul,eval_C,eval_X,eval_pow,eval_prod]
  change σ*(a^k*∏j∈s.seed,n j)-(∏j∈s.seed,d j)=0
  linear_combination E

theorem actual_transparent_seed_rank_bound (lo:Bool){p q:ℂ}(hp:p≠0)(hq:q≠0)
    (a w:J→ℂ)(na:∀i,a i≠0)(nw:∀j,w j≠0)(I:Function.Injective a)
    (s:ActualTransparentPairInventory w){k:ℕ}(hk:0<k){σ:ℂ}(ns:σ≠0)
    (R:∀i j,regular (halfTurnFlavor p q) (actualRingRatio lo (a i) (w j)))
    (E:∀i,σ*((a i)^k*∏j:J,actualRingMatter lo (halfTurnFlavor p q) (a i) (w j))=1):
    Fintype.card J≤k+2*s.seed.card:=by
  let P:=actualTransparentSeedPolynomial lo (halfTurnFlavor p q) k σ w s.seed
  have D:P.natDegree=k+2*s.seed.card:=actual_transparent_seed_degree lo _ hk ns w s.seed
  have nz:P≠0:=by intro T;rw [T,natDegree_zero] at D;omega
  let Z:Finset ℂ:=univ.image a
  have C:Z.card=Fintype.card J:=by simp [Z,card_image_of_injective _ I]
  have H:Z.val⊆P.roots:=by
    intro b hb
    obtain ⟨i,_,rfl⟩:=mem_image.mp (show b∈Z from hb)
    apply (mem_roots nz).mpr
    exact actual_transparent_seed_polynomial_root lo hp hq (a i) (na i) w nw s k σ (R i) (E i)
  have T:=card_le_degree_of_subset_roots H
  rwa [C,D] at T

theorem actual_original_lower_transparent_seed_bound {p q:ℂ}(hp:p≠0)(hq:q≠0)
    {x y:J→ℂ}{k:ℕ}(hk:0<k){τ:ℂ}(R:configurationRegular (halfTurnFlavor p q) x y)
    (S:solutions k τ (halfTurnFlavor p q) x y)(I:Function.Injective x)(s:ActualTransparentPairInventory y):
    Fintype.card J≤k+2*s.seed.card:=by
  apply actual_transparent_seed_rank_bound true hp hq x y R.1 R.2.1 I s hk one_ne_zero R.2.2
  intro i
  simpa only [actualRingMatter,actualRingRatio,if_true,one_mul,lowRow] using S.1 i

theorem actual_original_upper_transparent_seed_bound {p q:ℂ}(hp:p≠0)(hq:q≠0)
    {x y:J→ℂ}{k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(R:configurationRegular (halfTurnFlavor p q) x y)
    (S:solutions k τ (halfTurnFlavor p q) x y)(I:Function.Injective y)(s:ActualTransparentPairInventory x):
    Fintype.card J≤k+2*s.seed.card:=by
  apply actual_transparent_seed_rank_bound false hp hq y x R.2.1 R.1 I s hk nt (fun j i=>R.2.2 i j)
  intro j
  simpa only [actualRingMatter,actualRingRatio,Bool.false_eq_true,if_false,highRow] using S.2 j

#print axioms actual_original_lower_transparent_seed_bound
#print axioms actual_original_upper_transparent_seed_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
