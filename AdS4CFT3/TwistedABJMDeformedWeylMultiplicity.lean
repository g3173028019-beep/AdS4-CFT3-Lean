import AdS4CFT3.TwistedABJMPairedTrueVacuumGerms
import AdS4CFT3.TwistedABJMReciprocalWilsonOccupations
/-! # Fixed-rank lower bound transverse to the reciprocal torus, modulo the two Weyl groups
Analytic continuation of one labeled solution alone does not count Weyl
orbits. For finitely many occupied vacua, equality of two moving
unordered images sufficiently near zero would force equality of the
initial images. This yields distinct, genuinely regular deformed
solutions indexed by every original pair of N-element occupations, on
a *common* (rank-dependent) neighborhood. It is only a lower bound. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Filter
variable {N k:ℕ}
def cartanImage (x:Fin N→ℂ):Finset ℂ:=univ.image x

private theorem image_of_rank_sort (U:Finset ℂ)(s:U.card=N):
    cartanImage (sortedSpectrum U s)=U:=by
  ext z;constructor
  · intro h;obtain ⟨i,_,rfl⟩:=mem_image.mp h;exact sorted_in _ _ _
  · intro h;let q:U:=⟨z,h⟩
    exact mem_image.mpr ⟨U.equivFinOfCardEq s q,mem_univ _,congrArg Subtype.val ((U.equivFinOfCardEq s).symm_apply_apply q)⟩

private theorem continuous_image_reflects_equality (f g:ℂ→Fin N→ℂ)
    (cf:∀i,ContinuousAt (fun t=>f t i) 0)(cg:∀i,ContinuousAt (fun t=>g t i) 0):
    ∀ᶠt:ℂ in 𝓝 0,cartanImage (f t)=cartanImage (g t)→cartanImage (f 0)=cartanImage (g 0):=by
  have reflect(i j:Fin N):∀ᶠt:ℂ in 𝓝 0,f t i=g t j→f 0 i=g 0 j:=by
    by_cases e:f 0 i=g 0 j
    · exact .of_forall (fun _ _=>e)
    · have nw:=((cf i).sub (cg j)).eventually_ne (sub_ne_zero.mpr e)
      filter_upwards [nw] with t h;exact fun eq=>False.elim (h (sub_eq_zero.mpr eq))
  filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (reflect i))] with t rt
  intro e;ext z;constructor
  · intro hz;obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    have mem:f t i∈cartanImage (g t):=e ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨j,_,eq⟩:=mem_image.mp mem
    exact mem_image.mpr ⟨j,mem_univ _,(rt i j eq.symm).symm⟩
  · intro hz;obtain ⟨j,_,rfl⟩:=mem_image.mp hz
    have mem:g t j∈cartanImage (f t):=e.symm ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
    obtain ⟨i,_,eq⟩:=mem_image.mp mem
    exact mem_image.mpr ⟨i,mem_univ _,rt i j eq⟩

theorem uniform_neighborhood_of_distinct_physical_Weyl_branches {a b τ ω:ℂ}
    (w:IsPrimitiveRoot ω k)(hk:0<k)(na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k):
    ∃L U:PairedStates N k τ a b→ℂ→Fin N→ℂ,
      (∀ᶠt:ℂ in 𝓝 0,Function.Injective (fun P=>(cartanImage (L P t),cartanImage (U P t))) ∧
        ∀P,solutions k τ (deformPair a b t) (L P t) (U P t) ∧
          configurationRegular (deformPair a b t) (L P t) (U P t) ∧
          Function.Injective (L P t) ∧ Function.Injective (U P t)):=by
  let S:=PairedStates N k τ a b
  let e:=occupationEquiv w hk N na nb nt A B
  letI:Fintype S:=Fintype.ofEquiv ↥(twoRootLists ω k hk N τ) e.symm
  let x(P:S):Fin N→ℂ:=sortedSpectrum P.val.val.1 P.property.1
  let y(P:S):Fin N→ℂ:=sortedSpectrum P.val.val.2 P.property.2
  have germs(P:S):∃G,PairedPhysicalGerm k a b τ (x P) (y P) G:=
    all_occupied_configurations_leave_the_paired_torus hk na nb nt P
  choose G valid using germs
  let L(P:S)(t:ℂ):Fin N→ℂ:=shiftedLower k (x P) (G P t)
  let U(P:S)(t:ℂ):Fin N→ℂ:=shiftedUpper k (y P) (G P t)
  have zL(P:S):L P 0=x P:=by funext i;simp [L,shiftedLower,(valid P).1]
  have zU(P:S):U P 0=y P:=by funext i;simp [U,shiftedUpper,(valid P).1]
  have coord(P:S)(i:Fin N⊕Fin N):ContinuousAt (fun t=>G P t i) 0:=
    (continuous_apply i).continuousAt.comp (valid P).2.1.continuousAt
  have cl(P:S)(i:Fin N):ContinuousAt (fun t=>L P t i) 0:=
    continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp ((coord P (.inl i)).div_const (k:ℂ)))
  have cu(P:S)(i:Fin N):ContinuousAt (fun t=>U P t i) 0:=
    continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp ((coord P (.inr i)).div_const (k:ℂ)))
  have old(P Q:S):∀ᶠt:ℂ in 𝓝 0,
      (cartanImage (L P t),cartanImage (U P t))=(cartanImage (L Q t),cartanImage (U Q t))→P=Q:=by
    filter_upwards [continuous_image_reflects_equality (L P) (L Q) (cl P) (cl Q),
      continuous_image_reflects_equality (U P) (U Q) (cu P) (cu Q)] with t hp hq
    intro eq
    have l:=hp (congrArg Prod.fst eq);have u:=hq (congrArg Prod.snd eq)
    simp only [zL,zU,x,y,image_of_rank_sort] at l u
    exact Subtype.ext (Subtype.ext (Prod.ext l u))
  have safety(P:S):∀ᶠt:ℂ in 𝓝 0,
      solutions k τ (deformPair a b t) (L P t) (U P t) ∧ configurationRegular (deformPair a b t) (L P t) (U P t) ∧
      Function.Injective (L P t) ∧ Function.Injective (U P t):=by
    have h:=selected_branch_safely_perturbs (x P) (y P) (fun i=>P.val.property.1.1 _ (sorted_in _ _ i))
      (fun j=>P.val.property.1.2 _ (sorted_in _ _ j)) (sorted_simple _ _) (sorted_simple _ _)
      (fun i j=>P.val.property.2.2 _ (sorted_in _ _ i) _ (sorted_in _ _ j)) (valid P)
    filter_upwards [(valid P).2.2.1,h] with t sol safe
    exact ⟨sol,safe.2.2,safe.1,safe.2.1⟩
  refine ⟨L,U,?_⟩
  filter_upwards [eventually_all.mpr (fun P=>eventually_all.mpr (old P)),eventually_all.mpr safety] with t inj legal
  exact ⟨fun ⦃P Q⦄=>inj P Q,legal⟩

#print axioms uniform_neighborhood_of_distinct_physical_Weyl_branches
end AdS4CFT3.Twisted.CyclicSector

