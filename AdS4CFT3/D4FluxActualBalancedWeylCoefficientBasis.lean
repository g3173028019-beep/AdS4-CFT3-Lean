import AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits
import AdS4CFT3.D4FluxActualIndependentFluxBlockOrbit
import AdS4CFT3.D4FluxActualMultiflavorGeneratorCount

/-! # Actual fixed-electric-degree mixed-flavor polynomial coefficient space

For one equal flux block of rank n and electric weight p, the exponent
space is exactly n independently selected four-flavor rows of sum p.
Actual Weyl invariant coefficients are constant on each genuine row
multiset, with no orbit-size factor. Arbitrary functions of these
multisets extend to actual polynomials by their canonical monomial
sum. This identifies the true balanced Weyl polynomial vector space,
not merely an enumeration of candidate operators. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBalancedWeylCoefficientBasis
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualSingleFlavorDressingImage (ActualExponent permuteSlots)
open D4FluxActualMultiflavorResidualRing (row weight WeylInvariant)
open D4FluxActualBalancedBlockChartCovariants (Balanced)
open D4FluxActualVeroneseBraneLetters (degreeKRows)
open D4FluxActualFiniteTupleWeylOrbits (bag bag_permute bag_surjective actual_Weyl_orbit_iff)
variable {n p:ℕ}
abbrev Tuple (n p:ℕ):=Fin n→degreeKRows p
abbrev Bag (n p:ℕ):=Sym (degreeKRows p) n
local instance (p:ℕ):DecidableEq (degreeKRows p):=Classical.decEq _
def tupleExp (t:Tuple n p):ActualExponent n:=
  Finsupp.equivFunOnFinite.symm (fun ia=>(t ia.1).val ia.2)
@[simp] theorem tupleExp_entry (t:Tuple n p) (i:Fin n) (a:Fin 4):tupleExp t (i,a)=(t i).val a:=rfl
theorem tupleExp_injective:Function.Injective (tupleExp (n:=n) (p:=p)):=by
  intro s t H
  funext i
  apply Subtype.ext
  funext a
  exact congrArg (fun d:ActualExponent n=>d (i,a)) H
theorem tupleExp_row (t:Tuple n p) (i:Fin n):weight (row (tupleExp t) i)=p:=(t i).property
theorem tupleExp_surj_balanced (d:ActualExponent n)
    (H:∀i:Fin n,weight (row d i)=p):∃t:Tuple n p,tupleExp t=d:=by
  refine ⟨fun i=>⟨row d i,H i⟩,?_⟩
  ext ia
  rcases ia with ⟨i,a⟩
  rfl
theorem tupleExp_permute (π:Equiv.Perm (Fin n)) (t:Tuple n p):
    (tupleExp (t∘π)).mapDomain (permuteSlots π)=tupleExp t:=by
  ext ia
  rcases ia with ⟨i,a⟩
  obtain ⟨j,rfl⟩:=π.surjective i
  change ((tupleExp (t∘π)).mapDomain (π.prodCongr (Equiv.refl (Fin 4)))) ((π.prodCongr (Equiv.refl (Fin 4))) (j,a))=_
  rw [Finsupp.mapDomain_apply_of_injective ((π.prodCongr (Equiv.refl (Fin 4))).injective)]
  rfl
def sector (n p:ℕ):Submodule ℂ (Polys n) where
  carrier:={F|Balanced p F ∧ WeylInvariant F}
  zero_mem':=by
    refine ⟨?_,?_⟩
    · intro d h;simp at h
    · intro π;simp
  add_mem':=by
    intro F G hF hG
    refine ⟨?_,?_⟩
    · intro d hd i
      have H:=mem_support_iff.mp hd
      rw [MvPolynomial.coeff_add] at H
      by_cases E:F.coeff d=0
      · rw [E,zero_add] at H
        exact hG.1 d (mem_support_iff.mpr H) i
      · exact hF.1 d (mem_support_iff.mpr E) i
    · intro π;rw [map_add,hF.2 π,hG.2 π]
  smul_mem':=by
    intro a F hF
    refine ⟨?_,?_⟩
    · intro d hd i
      have H:=mem_support_iff.mp hd
      rw [MvPolynomial.coeff_smul] at H
      have E:F.coeff d≠0:=fun e=>H (by simp [e])
      exact hF.1 d (mem_support_iff.mpr E) i
    · intro π;rw [map_smul,hF.2 π]
theorem coefficient_on_orbit (F:sector n p) (s t:Tuple n p)
    (H:bag s=bag t):F.val.coeff (tupleExp s)=F.val.coeff (tupleExp t):=by
  obtain ⟨π,rfl⟩:=(actual_Weyl_orbit_iff s t).mp H
  have E:=coeff_rename_mapDomain (R:=ℂ) (permuteSlots π)
    ((π.prodCongr (Equiv.refl (Fin 4))).injective) F.val (tupleExp (t∘π))
  rw [F.property.2 π,tupleExp_permute] at E
  exact E.symm
def representative (s:Bag n p):Tuple n p:=Classical.choose (bag_surjective s)
theorem representative_bag (s:Bag n p):bag (representative s)=s:=Classical.choose_spec (bag_surjective s)
def toCoeffs (F:sector n p) (s:Bag n p):ℂ:=F.val.coeff (tupleExp (representative s))
theorem toCoeffs_bag (F:sector n p) (t:Tuple n p):toCoeffs F (bag t)=F.val.coeff (tupleExp t):=
  coefficient_on_orbit F _ _ (representative_bag (bag t))
def raw (v:Bag n p→ℂ):Polys n:=∑t:Tuple n p,monomial (tupleExp t) (v (bag t))
theorem coeff_raw (v:Bag n p→ℂ) (t:Tuple n p):(raw v).coeff (tupleExp t)=v (bag t):=by
  classical
  unfold raw
  rw [coeff_sum,Finset.sum_eq_single t]
  · simp
  · intro s _ H
    rw [coeff_monomial,if_neg (fun e=>H (tupleExp_injective e).symm)]
  · simp
theorem coeff_raw_outside (v:Bag n p→ℂ) (d:ActualExponent n)
    (H:¬∃t:Tuple n p,tupleExp t=d):(raw v).coeff d=0:=by
  classical
  rw [raw,coeff_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [coeff_monomial,if_neg (fun e=>H ⟨t,e.symm⟩)]
theorem raw_balanced (v:Bag n p→ℂ):Balanced p (raw v):=by
  intro d hd i
  have H:∃t:Tuple n p,tupleExp t=d:=by
    by_contra E
    exact (mem_support_iff.mp hd) (coeff_raw_outside v d E)
  obtain ⟨t,rfl⟩:=H
  exact tupleExp_row t i
theorem raw_weyl (v:Bag n p→ℂ):WeylInvariant (raw v):=by
  intro π
  unfold raw
  rw [map_sum]
  let e:Tuple n p≃Tuple n p:=Equiv.arrowCongr π (Equiv.refl _)
  have E (t:Tuple n p):rename (permuteSlots π) (monomial (tupleExp t) (v (bag t)))=
      monomial (tupleExp (e t)) (v (bag (e t))):=by
    have I:e t=t∘π.symm:=rfl
    have T:(e t)∘π=t:=by
      funext i;simp [I,Function.comp_def]
    have D:(tupleExp t).mapDomain (permuteSlots π)=tupleExp (e t):=by
      calc
        _=(tupleExp ((e t)∘π)).mapDomain (permuteSlots π):=congrArg (fun w=> (tupleExp w).mapDomain (permuteSlots π)) T.symm
        _=_:=tupleExp_permute π (e t)
    rw [rename_monomial,D]
    rw [I,bag_permute]
  simp_rw [E]
  exact Equiv.sum_comp e (fun t=>monomial (tupleExp t) (v (bag t)))
def fromCoeffs (v:Bag n p→ℂ):sector n p:=⟨raw v,raw_balanced v,raw_weyl v⟩
theorem from_to (F:sector n p):fromCoeffs (toCoeffs F)=F:=by
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  change (raw (toCoeffs F)).coeff d=F.val.coeff d
  by_cases H:∃t:Tuple n p,tupleExp t=d
  · obtain ⟨t,rfl⟩:=H
    rw [coeff_raw,toCoeffs_bag]
  · rw [coeff_raw_outside _ _ H]
    by_contra E
    exact H (tupleExp_surj_balanced d (F.property.1 d (mem_support_iff.mpr (Ne.symm E))))
theorem to_from (v:Bag n p→ℂ):toCoeffs (fromCoeffs v)=v:=by
  funext s
  change (raw v).coeff (tupleExp (representative s))=v s
  rw [coeff_raw,representative_bag]
def exactCoefficientEquiv (n p:ℕ):sector n p≃ₗ[ℂ](Bag n p→ℂ) where
  toFun:=toCoeffs
  invFun:=fromCoeffs
  left_inv:=from_to
  right_inv:=to_from
  map_add' F G:=by funext s;exact MvPolynomial.coeff_add _ _ _
  map_smul' a F:=by funext s;exact MvPolynomial.coeff_smul _ _ _
end AdS4CFT3.D4FluxActualBalancedWeylCoefficientBasis
#print axioms AdS4CFT3.D4FluxActualBalancedWeylCoefficientBasis.exactCoefficientEquiv
