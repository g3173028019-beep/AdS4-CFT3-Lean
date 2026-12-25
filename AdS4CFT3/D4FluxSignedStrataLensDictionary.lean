import AdS4CFT3.D4FluxSymmetricLensWavefunctions
import AdS4CFT3.D4FluxSignedGroundCharacter

/-! # From a signed GNO sector to waves on identifiable lens-particle configurations

Complete polynomial gauge dressings at *all* magnetic stacks map
linearly onto the polarized scalar KK wavefunctions of the same
momentum partition. This is a concrete evaluation on products of
symmetric powers of S⁷/Zₖ: identical particles are unordered
within each momentum, different momenta remain distinguishable.
The dictionary acts on arbitrary entangled coefficients, not just
pure products. The physical input is the standard correspondence
of these protected leading ABJM modes to free supergravity modes;
this is not a proof of bulk interactions or of the whole duality. -/
noncomputable section
namespace AdS4CFT3.D4FluxSignedStrataLensDictionary
open D4FluxExtremalKKDoublet (Mode wave level lens_independent)
open D4FluxKKProductWaves (pair pair_free)
open D4FluxSymmetricLensWavefunctions (descend faithful)
open D4FluxSignedGroundCompactDictionary (Strata blocks invariant)
open D4FluxAllStrataDressingSpace (Labels sector dictionary)
open D4FluxAllStrataRegularOperators (Ring entries regular)
open D4FluxAllRankSignedIndexGround (Flux)
open D4FluxSignedGroundCharacter (assembledStrata)
def localBasis (k:ℕ) [NeZero k] (a:ℕ×ℤ):
    Sym (Mode k a.2) a.1→Sym (Gravity.Lens k) a.1→ℂ:=
  fun s=>descend (wave k a.2) a.1 (Pi.basisFun ℂ _ s)
theorem local_free (k:ℕ) [NeZero k] (a:ℕ×ℤ):LinearIndependent ℂ (localBasis k a) := by
  exact (Pi.basisFun ℂ (Sym (Mode k a.2) a.1)).linearIndependent.map' (descend (wave k a.2) a.1)
    (LinearMap.ker_eq_bot_of_injective (faithful _ (lens_independent k a.2) a.1))
@[reducible] def Positions (k:ℕ):Strata→Type
  | []=>Unit
  | a::t=>Sym (Gravity.Lens k) a.1×Positions k t
def family (k:ℕ) [NeZero k]:(t:Strata)→Labels (blocks k t)→Positions k t→ℂ
  | []=>fun _ _=>1
  | a::t=>pair (localBasis k a) (family k t)
theorem independent (k:ℕ) [NeZero k]:(t:Strata)→LinearIndependent ℂ (family k t)
  | []=>by
    apply Fintype.linearIndependent_iff.mpr;intro g H i
    have e:=congrFun H ();cases i;simpa [family,Finset.sum_apply] using e
  | a::t=>pair_free (local_free k a) (independent k t)
def synth (k:ℕ) [NeZero k] (t:Strata):(Labels (blocks k t)→ℂ)→ₗ[ℂ](Positions k t→ℂ) where
  toFun c:=∑u,c u • family k t u
  map_add' c d:=by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r c:=by simp [Finset.smul_sum,smul_smul]
theorem independent_coefficients (k:ℕ) [NeZero k] (t:Strata):Function.Injective (synth k t) := by
  apply LinearMap.ker_eq_bot.mp;apply eq_bot_iff.mpr;intro c h
  change ∑u,c u • family k t u=0 at h
  exact funext (Fintype.linearIndependent_iff.mp (independent k t) c h)
def Bulk (k:ℕ) [NeZero k] (t:Strata):=LinearMap.range (synth k t)
def waves (k:ℕ) [NeZero k] (t:Strata):sector (blocks k t)≃ₗ[ℂ]Bulk k t:=
  (dictionary (blocks k t)).symm.trans (LinearEquiv.ofInjective (synth k t) (independent_coefficients k t))
theorem on_operator (k:ℕ) [NeZero k] (t:Strata) (c:Labels (blocks k t)→ℂ) (x:Positions k t):
    (waves k t (dictionary (blocks k t) c)).val x=∑u,c u*family k t u x := by
  change (synth k t ((dictionary _).symm (dictionary _ c))) x=_
  rw [LinearEquiv.symm_apply_apply];simp [synth,Finset.sum_apply]
theorem physical_pairing {N:ℕ} (k:ℕ) [NeZero k] (m:Flux N) (F:Ring (blocks k (assembledStrata m)))
    (G:invariant k (assembledStrata m) (fun z=>MvPolynomial.eval (entries _ z) F)):
    ∃!b:Bulk k (assembledStrata m),∃c:Labels (blocks k (assembledStrata m))→ℂ,
      regular _ c=F ∧ b=waves k _ (dictionary _ c) := by
  obtain ⟨c,H,U⟩:=(D4FluxSignedGroundCharacter.occupations k m F).mp G
  refine ⟨waves k _ (dictionary _ c),⟨c,H,rfl⟩,?_⟩
  rintro b ⟨d,J,rfl⟩;rw [U d J]
theorem every_bulk {N:ℕ} (k:ℕ) [NeZero k] (m:Flux N) (b:Bulk k (assembledStrata m)):
    ∃F:Ring (blocks k (assembledStrata m)),invariant k (assembledStrata m) (fun z=>MvPolynomial.eval (entries _ z) F)
      ∧ ∃c:Labels (blocks k (assembledStrata m))→ℂ,regular _ c=F ∧ b=waves k _ (dictionary _ c) := by
  let t:=assembledStrata m
  obtain ⟨O,rfl⟩:=(waves k t).surjective b
  obtain ⟨c,rfl⟩:=(dictionary (blocks k t)).surjective O
  refine ⟨regular _ c, (D4FluxSignedGroundCharacter.occupations k m _).mpr ?_,c,rfl,rfl⟩
  apply (D4FluxAllStrataRegularOperators.exact_normal_form _ _).mp
  have e:(fun z=>MvPolynomial.eval (entries _ z) (regular (blocks k t) c))=(dictionary (blocks k t) c).val:=
    funext (D4FluxAllStrataRegularOperators.evaluation _ _)
  rw [e];exact (dictionary _ c).property
end AdS4CFT3.D4FluxSignedStrataLensDictionary
#print axioms AdS4CFT3.D4FluxSignedStrataLensDictionary.physical_pairing
#print axioms AdS4CFT3.D4FluxSignedStrataLensDictionary.every_bulk
