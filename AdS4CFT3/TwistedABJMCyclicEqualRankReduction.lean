import AdS4CFT3.TwistedABJMCyclicWeylVacuumBijection
/-! # Equal physical gauge ranks and representative-free center-fixed reduction
The full unordered quotient restricts to the stratum U(dm)×U(dm)
without assuming an identification of the eigenvalues at the two
nodes. The reduced m-element spectra can be relabeled independently.
The following lemmas move their exact Bethe rows, chiral divisors and
nonzero roots onto the chosen finite labels used by the handle. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {d:ℕ}{ω:ℂ}

def bothRanks (n:ℕ)(P:Finset ℂ×Finset ℂ):Prop:=P.1.card=n ∧ P.2.card=n
abbrev EqualFixed (N:ℕ)(ω:ℂ)(k:ℕ)(τ:ℂ)(Y:Flavors):={P:FixedVacua ω k τ Y//bothRanks N P.val}
abbrev EqualReduced (m k:ℕ)(τ:ℂ)(Y:Flavors):={P:ReducedVacua k τ Y//bothRanks m P.val}

def equal_rank_vacuum_equivalence (h:IsPrimitiveRoot ω d)(hd:0<d)(m κ:ℕ)(τ:ℂ)(Y:Flavors):
    EqualFixed (m*d) ω (d*κ) τ Y≃EqualReduced m κ τ (powered d Y):=by
  apply Equiv.subtypeEquiv (all_fixed_weyl_vacua h hd κ τ Y)
  rintro ⟨⟨U,V⟩,⟨nu,nv⟩,⟨cu,cv⟩,sol,reg⟩
  change (U.card=m*d ∧ V.card=m*d)↔((imageBelow d U).card=m ∧ (imageBelow d V).card=m)
  rw [exact_spectrum_rank h hd nu cu,exact_spectrum_rank h hd nv cv]
  constructor
  · rintro ⟨u,v⟩;exact ⟨Nat.eq_of_mul_eq_mul_right hd u,Nat.eq_of_mul_eq_mul_right hd v⟩
  · rintro ⟨u,v⟩;rw [u,v];exact ⟨rfl,rfl⟩

def sortedSpectrum {m:ℕ}(U:Finset ℂ)(sz:U.card=m):Fin m→ℂ:=fun i=>(U.equivFinOfCardEq sz).symm i
theorem sorted_in (U:Finset ℂ){m:ℕ}(sz:U.card=m)(i:Fin m):sortedSpectrum U sz i∈U:=((U.equivFinOfCardEq sz).symm i).property
theorem sorted_simple (U:Finset ℂ){m:ℕ}(sz:U.card=m):Function.Injective (sortedSpectrum U sz):=
  Subtype.val_injective.comp (U.equivFinOfCardEq sz).symm.injective

theorem label_product (U:Finset ℂ){m:ℕ}(sz:U.card=m)(f:ℂ→ℂ):
    (∏i:Fin m,f (sortedSpectrum U sz i))=∏z∈U,f z:=by
  rw [←Finset.prod_coe_sort U f]
  exact Equiv.prod_comp (U.equivFinOfCardEq sz).symm (fun p:U=>f p.val)

theorem sorted_solution {m k:ℕ}{τ:ℂ}{Y:Flavors}{U V:Finset ℂ}
    (u:U.card=m)(v:V.card=m)(bethe:setRows k τ Y U V):
    solutions k τ Y (sortedSpectrum U u) (sortedSpectrum V v):=by
  constructor
  · intro i;unfold lowRow
    rw [label_product V v (fun z=>matter Y (z/sortedSpectrum U u i))]
    exact bethe.1 _ (sorted_in U u i)
  · intro j;unfold highRow
    rw [label_product U u (fun z=>matter Y (sortedSpectrum V v j/z))]
    exact bethe.2 _ (sorted_in V v j)

def rootSection {m:ℕ}(d:ℕ)(hd:0<d)(U:Finset ℂ)(sz:U.card=m):Fin m→ℂ:=
  fun i=>nthChoice d hd (sortedSpectrum U sz i)

theorem sorted_powers {m:ℕ}(d:ℕ)(hd:0<d)(U:Finset ℂ)(sz:U.card=m):
    quotientPoint d (rootSection d hd U sz)=sortedSpectrum U sz:=funext (fun _=>nth_valid hd _)

theorem root_section_nonzero {m:ℕ}(d:ℕ)(hd:0<d)(U:Finset ℂ)(sz:U.card=m)(nz:noZero U):
    ∀i,rootSection d hd U sz i≠0:=by
  intro i eq
  have h:=congrFun (sorted_powers d hd U sz) i
  change rootSection d hd U sz i^d=sortedSpectrum U sz i at h
  rw [eq,zero_pow hd.ne'] at h;exact nz _ (sorted_in U sz i) h.symm

theorem simple_regular_sections {m:ℕ}(d:ℕ)(hd:0<d)(Y:Flavors)(U V:Finset ℂ)(u:U.card=m)(v:V.card=m)
    (reg:setRegular (powered d Y) U V):∀i j,regular (powered d Y) ((rootSection d hd V v j/rootSection d hd U u i)^d):=by
  intro i j;rw [div_pow];simp only [rootSection,nth_valid];exact reg _ (sorted_in U u i) _ (sorted_in V v j)

theorem canonical_source_regular_lift (h:IsPrimitiveRoot ω d)(hd:0<d){m κ:ℕ}{τ:ℂ}{Y:Flavors}
    (P:EqualReduced m κ τ (powered d Y)):
    solutions (d*κ) τ Y
      (spread ω (rootSection d hd P.val.val.1 P.property.1):Fin m×Fin d→ℂ)
      (spread ω (rootSection d hd P.val.val.2 P.property.2)):=by
  apply (quotient_bethe_iff h hd κ τ Y _ _).mpr
  rw [sorted_powers,sorted_powers]
  exact sorted_solution _ _ P.val.property.2.1

#print axioms equal_rank_vacuum_equivalence
#print axioms canonical_source_regular_lift
end AdS4CFT3.Twisted.CyclicSector
