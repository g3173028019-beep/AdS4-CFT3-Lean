import AdS4CFT3.D4FluxActualMultiflavorFixedChargeMultiplicity

/-! # Actual coefficient orbit space for arbitrary nonuniform flux profiles

The true Cartesian variables are the dependent disjoint union of the
four-flavor slots in each equal-flux block. The block-balanced exponent
space is the product of the actual row alphabets; the independent
Weyl action makes each block's row multiset the complete orbit
invariant. This identifies the entire genuine nonuniform-sector
polynomial coefficient space and supplies a basis with no assumed
factorization, Hilbert series, or generic distinct eigenvalues. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualNonuniformFluxCoefficientSpace
open MvPolynomial
open D4FluxActualIndependentFluxBlockOrbit
open D4FluxActualBalancedWeylCoefficientBasis (Tuple Bag tupleExp tupleExp_injective tupleExp_row representative representative_bag)
open D4FluxActualFiniteTupleWeylOrbits (bag bag_permute actual_Weyl_orbit_iff)
open D4FluxActualMultiflavorResidualRing (row weight)
open D4FluxActualSingleFlavorDressingImage (permuteSlots)
open D4FluxActualVeroneseBraneLetters (degreeKRows)
local instance (p:ℕ):DecidableEq (degreeKRows p):=Classical.decEq _
variable {b:ℕ} (rank p:Fin b→ℕ)
abbrev Tuples:=∀c:Fin b,Tuple (rank c) (p c)
abbrev Bags:=∀c:Fin b,Bag (rank c) (p c)
def bags (t:Tuples rank p):Bags rank p:=fun c=>bag (t c)
def representatives (s:Bags rank p):Tuples rank p:=fun c=>representative (s c)
theorem bags_representatives (s:Bags rank p):bags rank p (representatives rank p s)=s:=by
  funext c
  exact representative_bag (s c)
def tupleExponent (t:Tuples rank p):Ex rank:=
  Finsupp.equivFunOnFinite.symm (fun v=>tupleExp (t v.1) v.2)
@[simp] theorem tupleExponent_entry (t:Tuples rank p) (v:Vars rank):
    tupleExponent rank p t v=tupleExp (t v.1) v.2:=rfl
theorem tuple_block_exponent (t:Tuples rank p) (c:Fin b):
    exponent rank (tupleExponent rank p t) c=tupleExp (t c):=by
  ext ia;rfl
theorem tupleExponent_injective:Function.Injective (tupleExponent rank p):=by
  intro s t H
  funext c
  apply tupleExp_injective
  rw [←tuple_block_exponent rank p s c,←tuple_block_exponent rank p t c,H]
theorem tupleExponent_weight (t:Tuples rank p) (c:Fin b) (i:Fin (rank c)):
    weight (row (exponent rank (tupleExponent rank p t) c) i)=p c:=by
  rw [tuple_block_exponent]
  exact tupleExp_row (t c) i
theorem tupleExponent_surj (d:Ex rank)
    (H:∀c:Fin b,∀i:Fin (rank c),weight (row (exponent rank d c) i)=p c):
    ∃t:Tuples rank p,tupleExponent rank p t=d:=by
  refine ⟨fun c i=>⟨row (exponent rank d c) i,H c i⟩,?_⟩
  ext v
  rcases v with ⟨c,i,a⟩
  rfl
def permuteVars (π:BlockPerm rank):Equiv.Perm (Vars rank):=
  Equiv.sigmaCongrRight (fun c=>(π c).prodCongr (Equiv.refl _))
def permuteTuples (π:BlockPerm rank):Equiv.Perm (Tuples rank p):=
  Equiv.piCongrRight (fun c=>Equiv.arrowCongr (π c) (Equiv.refl _))
theorem permuteTuples_apply (π:BlockPerm rank) (t:Tuples rank p) (c:Fin b):
    permuteTuples rank p π t c=t c∘(π c).symm:=rfl
theorem bags_permute (π:BlockPerm rank) (t:Tuples rank p):
    bags rank p (permuteTuples rank p π t)=bags rank p t:=by
  funext c
  exact bag_permute (π c).symm (t c)
theorem same_bags_iff (s t:Tuples rank p):
    bags rank p s=bags rank p t ↔ ∃π:BlockPerm rank,s=permuteTuples rank p π t:=by
  constructor
  · intro H
    have E (c:Fin b):∃π:Equiv.Perm (Fin (rank c)),s c=t c∘π:=
      (actual_Weyl_orbit_iff (s c) (t c)).mp (congrFun H c)
    choose π Hπ using E
    refine ⟨fun c=>(π c).symm,?_⟩
    funext c
    rw [Hπ c,permuteTuples_apply,Equiv.symm_symm]
  · rintro ⟨π,rfl⟩;exact bags_permute rank p π t
theorem tupleExponent_permute (π:BlockPerm rank) (t:Tuples rank p):
    (tupleExponent rank p t).mapDomain (permuteVars rank π)=
      tupleExponent rank p (permuteTuples rank p π t):=by
  ext v
  rw [Finsupp.mapDomain_equiv_apply]
  rcases v with ⟨c,i,a⟩
  rfl
theorem eval_rename_vars (F:BlockPoly rank) (π:BlockPerm rank) (x:Cartan rank):
    evaluate rank (rename (permuteVars rank π) F) x=evaluate rank F (act rank π x):=by
  rw [evaluate,eval_rename]
  rfl
theorem invariant_rename_iff (F:BlockPoly rank):
    BlockInvariant rank F ↔ ∀π:BlockPerm rank,rename (permuteVars rank π) F=F:=by
  constructor
  · intro H π
    apply MvPolynomial.funext
    intro x
    have E:=H π (fun c ia=>x ⟨c,ia⟩)
    change eval x (rename (permuteVars rank π) F)=eval x F
    exact (eval_rename_vars rank F π (fun c ia=>x ⟨c,ia⟩)).trans E
  · intro H π x
    rw [←eval_rename_vars,H π]
def sector:Submodule ℂ (BlockPoly rank) where
  carrier:={F|BlockBalanced rank p F ∧ BlockInvariant rank F}
  zero_mem':=by
    refine ⟨?_,?_⟩
    · intro d hd;simp at hd
    · intro π x;simp [evaluate]
  add_mem':=by
    intro F G hf hg
    refine ⟨?_,?_⟩
    · intro d hd c i
      have E:=mem_support_iff.mp hd
      rw [MvPolynomial.coeff_add] at E
      by_cases h:F.coeff d=0
      · rw [h,zero_add] at E
        exact hg.1 d (mem_support_iff.mpr E) c i
      · exact hf.1 d (mem_support_iff.mpr h) c i
    · intro π x
      unfold evaluate
      rw [map_add,map_add]
      exact congrArg₂ (·+·) (hf.2 π x) (hg.2 π x)
  smul_mem':=by
    intro a F hf
    refine ⟨?_,?_⟩
    · intro d hd c i
      have E:=mem_support_iff.mp hd
      rw [MvPolynomial.coeff_smul] at E
      have H:F.coeff d≠0:=fun h=>E (by simp [h])
      exact hf.1 d (mem_support_iff.mpr H) c i
    · intro π x
      unfold evaluate
      rw [smul_eq_C_mul,map_mul,map_mul,eval_C,eval_C]
      exact congrArg (a*·) (hf.2 π x)
theorem orbit_coeff (F:sector rank p) (s t:Tuples rank p)
    (H:bags rank p s=bags rank p t):
    F.val.coeff (tupleExponent rank p s)=F.val.coeff (tupleExponent rank p t):=by
  obtain ⟨π,rfl⟩:=(same_bags_iff rank p s t).mp H
  have E:=coeff_rename_mapDomain (R:=ℂ) (permuteVars rank π) (permuteVars rank π).injective
    F.val (tupleExponent rank p t)
  rw [(invariant_rename_iff rank F.val).mp F.property.2 π,tupleExponent_permute rank p π t] at E
  exact E
def toCoeffs (F:sector rank p) (s:Bags rank p):ℂ:=
  F.val.coeff (tupleExponent rank p (representatives rank p s))
theorem toCoeffs_bags (F:sector rank p) (t:Tuples rank p):
    toCoeffs rank p F (bags rank p t)=F.val.coeff (tupleExponent rank p t):=
  orbit_coeff rank p F _ _ (bags_representatives rank p (bags rank p t))
def raw (v:Bags rank p→ℂ):BlockPoly rank:=
  ∑t:Tuples rank p,monomial (tupleExponent rank p t) (v (bags rank p t))
theorem coeff_raw (v:Bags rank p→ℂ) (t:Tuples rank p):
    (raw rank p v).coeff (tupleExponent rank p t)=v (bags rank p t):=by
  classical
  rw [raw,coeff_sum,Finset.sum_eq_single t]
  · simp
  · intro s _ H
    rw [coeff_monomial,if_neg (fun e=>H (tupleExponent_injective rank p e).symm)]
  · simp
theorem coeff_raw_outside (v:Bags rank p→ℂ) (d:Ex rank)
    (H:¬∃t:Tuples rank p,tupleExponent rank p t=d):(raw rank p v).coeff d=0:=by
  classical
  rw [raw,coeff_sum]
  apply Finset.sum_eq_zero;intro t _
  rw [coeff_monomial,if_neg (fun e=>H ⟨t,e.symm⟩)]
theorem raw_balanced (v:Bags rank p→ℂ):BlockBalanced rank p (raw rank p v):=by
  intro d hd c i
  have H:∃t:Tuples rank p,tupleExponent rank p t=d:=by
    by_contra E
    exact (mem_support_iff.mp hd) (coeff_raw_outside rank p v d E)
  obtain ⟨t,rfl⟩:=H
  exact tupleExponent_weight rank p t c i
theorem raw_invariant (v:Bags rank p→ℂ):BlockInvariant rank (raw rank p v):=by
  apply (invariant_rename_iff rank _).mpr
  intro π
  unfold raw
  rw [map_sum]
  have E (t:Tuples rank p):
      rename (permuteVars rank π) (monomial (tupleExponent rank p t) (v (bags rank p t)))=
      monomial (tupleExponent rank p (permuteTuples rank p π t))
        (v (bags rank p (permuteTuples rank p π t))):=by
    rw [rename_monomial,tupleExponent_permute,bags_permute]
  simp_rw [E]
  exact Equiv.sum_comp (permuteTuples rank p π) (fun t=>monomial (tupleExponent rank p t) (v (bags rank p t)))
def fromCoeffs (v:Bags rank p→ℂ):sector rank p:=⟨raw rank p v,raw_balanced rank p v,raw_invariant rank p v⟩
theorem from_to (F:sector rank p):fromCoeffs rank p (toCoeffs rank p F)=F:=by
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  change (raw rank p (toCoeffs rank p F)).coeff d=F.val.coeff d
  by_cases H:∃t:Tuples rank p,tupleExponent rank p t=d
  · obtain ⟨t,rfl⟩:=H;rw [coeff_raw,toCoeffs_bags]
  · rw [coeff_raw_outside _ _ _ _ H]
    by_contra E
    exact H (tupleExponent_surj rank p d (F.property.1 d (mem_support_iff.mpr (Ne.symm E))))
theorem to_from (v:Bags rank p→ℂ):toCoeffs rank p (fromCoeffs rank p v)=v:=by
  funext s
  change (raw rank p v).coeff (tupleExponent rank p (representatives rank p s))=v s
  rw [coeff_raw,bags_representatives]
def coefficientEquiv:sector rank p≃ₗ[ℂ](Bags rank p→ℂ) where
  toFun:=toCoeffs rank p
  invFun:=fromCoeffs rank p
  left_inv:=from_to rank p
  right_inv:=to_from rank p
  map_add' F G:=by funext s;exact MvPolynomial.coeff_add _ _ _
  map_smul' a F:=by funext s;exact MvPolynomial.coeff_smul _ _ _
end AdS4CFT3.D4FluxActualNonuniformFluxCoefficientSpace
#print axioms AdS4CFT3.D4FluxActualNonuniformFluxCoefficientSpace.coefficientEquiv
