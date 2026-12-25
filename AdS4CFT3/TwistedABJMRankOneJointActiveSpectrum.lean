import AdS4CFT3.TwistedABJMActualJointFlavorHolonomyContinuation
import AdS4CFT3.TwistedABJMRankOneActualFullIndexFibres
/-! # Actual joint local spectrum exhaustion at rank one

All original abelian active roots have exactly k center
lifts for each regular k-th-root relative ratio, and there
can be at most k² active roots. Thus at any saturated base
with k² actual roots, the genuine smooth joint chemical and
topological source branches persist and exhaust the full
nearby actual Weyl spectrum: injectivity of the persisted
roots gives at least k², while the exact global rank-one
fiber bound gives at most k². This is a quantitative
finite-rank replacement for a general unproved properness
argument. The generic principal angles and finite-order
topological holonomies already shown to have all regular
ratios realize this saturated case, so every sufficiently
nearby balanced joint parameter admits the exact full
enumeration used by the physical complete-index derivative. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y:Flavors}

theorem rank_one_active_card_le_level_square(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y):
    Nat.card (Quotient (activeWeylSetoid 1 k τ Y))≤k^2:=by
  rw [Nat.card_congr (actualActiveWeylQuotientEquiv ny B),rank_one_active_card_eq_ratio_times_level hk nt ny B,pow_two]
  apply Nat.mul_le_mul_right
  unfold rankOneRegularRatioFinset
  calc
    _≤(nthRootsFinset k τ⁻¹).card:=card_filter_le _ _
    _=k:=by
      have w:=Complex.isPrimitiveRoot_exp k hk.ne'
      rw [nthRootsFinset_def,Multiset.toFinset_card_of_nodup (w.nthRoots_nodup (inv_ne_zero nt)),
        w.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq _ hk)]

theorem rank_one_active_original_saturated_count_of_quotient
    (ny:∀a,Y a≠0)(B:balanced Y)(C:Nat.card (ActiveQuotientPoint 1 k τ Y)=k^2):
    Nat.card (ActiveOriginalPoint 1 k τ Y)=k^2:=by
  let e:ActiveOriginalPoint 1 k τ Y≃ActiveQuotientPoint 1 k τ Y:=
    Equiv.ofBijective _ (rank_one_active_original_to_quotient_bijective ny B)
  exact (Nat.card_congr e).trans C

theorem rank_one_generic_principal_original_count {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ)
    {r:ℕ}(hk:0<k)(hr:0<r)(T:τ^r=1):
    Nat.card (ActiveOriginalPoint 1 k τ (phaseFugacity θ))=k^2:=
  rank_one_active_original_saturated_count_of_quotient (phaseFugacity_nonzero θ) (phaseFugacity_balanced P)
    (principal_generic_rank_one_exact_active_vacuum_count P I hk hr T)

theorem rank_one_joint_active_local_spectrum(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)
    (C:Nat.card (ActiveOriginalPoint 1 k τ Y)=k^2):
    let A:=ActiveOriginalPoint 1 k τ Y
    ∃G:A→JointFlavorHolonomyParam→CoeffPoint 1,
      (∀a,G a (Y,τ)=a.val)∧(∀a,ContDiffAt ℂ 2 (G a) (Y,τ))∧
      (∀ᶠp in 𝓝 (Y,τ),balanced p.1→
        Function.Injective (fun a:A=>G a p)∧∀a:A,ActiveOriginalVacuum k p.2 p.1 (G a p)):=by
  dsimp only
  let A:=ActiveOriginalPoint 1 k τ Y
  let e: A≃ActiveQuotientPoint 1 k τ Y:=
    Equiv.ofBijective _ (rank_one_active_original_to_quotient_bijective ny B)
  letI:Finite (ActiveQuotientPoint 1 k τ Y):=finite_active_quotient_spectrum 1 k τ Y
  letI:Finite A:=Finite.of_injective e e.injective
  letI:Fintype A:=Fintype.ofFinite _
  choose G G₀ Gs GA GU using fun a:A=>actual_joint_active_original_continuation ny B a.val a.property
  refine ⟨G,G₀,Gs,?_⟩
  have active:∀ᶠp in 𝓝 (Y,τ),∀a:A,balanced p.1→ActiveOriginalVacuum k p.2 p.1 (G a p):=
    eventually_all.mpr GA
  have inj:∀ᶠp in 𝓝 (Y,τ),Function.Injective (fun a:A=>G a p):=by
    have pair:∀ᶠp in 𝓝 (Y,τ),∀a b:A,a≠b→G a p≠G b p:=by
      apply eventually_all.mpr;intro a
      apply eventually_all.mpr;intro b
      by_cases eq:a=b
      · exact .of_forall (fun _ h=>False.elim (h eq))
      · have D:ContinuousAt (fun p:JointFlavorHolonomyParam=>G a p-G b p) (Y,τ):=
          (Gs a).continuousAt.sub (Gs b).continuousAt
        have E:G a (Y,τ)-G b (Y,τ)≠0:=by
          rw [G₀ a,G₀ b]
          exact sub_ne_zero.mpr (fun h=>eq (Subtype.ext h))
        exact (D.eventually_ne E).mono (fun p he _ q=>he (sub_eq_zero.mpr q))
    filter_upwards [pair] with p P
    intro a b E
    by_contra H
    exact P a b H E
  filter_upwards [active,inj] with p V I
  intro Bal
  exact ⟨I,fun a=>V a Bal⟩

theorem rank_one_saturated_injective_active_family_bijective {A:Type*}[Finite A]
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(C:Nat.card A=k^2)
    (G:A→CoeffPoint 1)(I:Function.Injective G)(V:∀a:A,ActiveOriginalVacuum k τ Y (G a)):
    Function.Bijective (fun a:A=>Quotient.mk (activeWeylSetoid 1 k τ Y)
      (⟨G a,V a⟩:ActiveOriginalPoint 1 k τ Y)):=by
  let X:=Quotient (activeWeylSetoid 1 k τ Y)
  let F:A→X:=fun a=>Quotient.mk _ (⟨G a,V a⟩:ActiveOriginalPoint 1 k τ Y)
  have J:Function.Injective F:=by
    intro a b E
    apply I
    apply rank_one_coefficient_map_injective
    exact Quotient.exact E
  letI:Fintype A:=Fintype.ofFinite _
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum 1 k τ ny B)
  have Q:Nat.card X≤k^2:=rank_one_active_card_le_level_square hk nt ny B
  have E:Fintype.card X≤Fintype.card A:=by
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,C]
    exact Q
  exact (Fintype.bijective_iff_injective_and_card F).mpr ⟨J,le_antisymm (Fintype.card_le_of_injective F J) E⟩

#print axioms rank_one_active_card_le_level_square
#print axioms rank_one_generic_principal_original_count
#print axioms rank_one_joint_active_local_spectrum
#print axioms rank_one_saturated_injective_active_family_bijective
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
