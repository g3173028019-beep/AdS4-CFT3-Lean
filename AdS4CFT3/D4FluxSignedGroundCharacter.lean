import AdS4CFT3.D4FluxSignedGroundCompactDictionary
import AdS4CFT3.D4FluxCanonicalOccupiedLayout
import AdS4CFT3.D4FluxAllStrataRefinedTrace
import AdS4CFT3.D4FluxSignedIndexGroundWitness

/-! # The protected lowest component for any matched signed color cocharacter

Assemble the actual compact centralizer of diag(m), rather than an
independently specified list of hypothetical stacks. Opposite signs
use the two opposite bifundamental flavor doublets. The exact
lowest Fock level, signed-gauge normal form, physical SU(2)² Cartan
trace on regular dressings, and dimension are thereby tied to one
and the same finite-rank flux input. The conventional localized
single-letter formula and interpretation of the compact singlet
projection as the leading protected index are physical inputs. -/
noncomputable section
namespace AdS4CFT3.D4FluxSignedGroundCharacter
open D4FluxAllRankSignedIndexGround (Flux)
open D4FluxCanonicalOccupiedLayout (name count multiplicity sum_over_values)
open D4FluxSignedGroundCompactDictionary (Strata blocks invariant operators)
open D4FluxAllStrataDressingSpace (Labels sector)
open D4FluxAllStrataRegularOperators (Ring entries regular)
open D4FluxAllStrataRefinedTrace (Parameters answer action)
def assembledStrata {N:ℕ} (m:Flux N):Strata:=
  List.ofFn (fun c:Fin (count m)=>(D4FluxCanonicalOccupiedLayout.multiplicity m c,name m c))
def fugacity (a:ℤ) (rPos rNeg:ℂ):ℂ:=if a<0 then rNeg else rPos
def parameters (k:ℕ) (rPos rNeg:ℂ):(t:Strata)→Parameters (blocks k t)
  | []=>()
  | a::t=>(fugacity a.2 rPos rNeg,parameters k rPos rNeg t)
def flavor (k:ℕ) (rPos rNeg:ℂ) (a:ℕ×ℤ):ℂ:=
  D4FluxAnyRankFlavorCharacter.symmetricCharacter a.1 (k*a.2.natAbs) (fugacity a.2 rPos rNeg)
theorem trace_stacks (k:ℕ) (t:Strata) (rPos rNeg:ℂ):
    answer (blocks k t) (parameters k rPos rNeg t)=(t.map (flavor k rPos rNeg)).prod := by
  induction t with
  | nil=>rfl
  | cons a t ih=>change _*answer (blocks k t) (parameters k rPos rNeg t)=_;rw [ih];rfl
theorem occupations {N:ℕ} (k:ℕ) (m:Flux N) (F:Ring (blocks k (assembledStrata m))):
    invariant k (assembledStrata m) (fun z=>MvPolynomial.eval (entries _ z) F) ↔
    ∃!q:Labels (blocks k (assembledStrata m))→ℂ,regular _ q=F:=operators k _ F
theorem character {N:ℕ} (k:ℕ) (m:Flux N) (rPos rNeg:ℂ):
    LinearMap.trace ℂ (sector (blocks k (assembledStrata m)))
      (action _ (parameters k rPos rNeg (assembledStrata m)))=
    ∏c:Fin (count m),D4FluxAnyRankFlavorCharacter.symmetricCharacter (D4FluxCanonicalOccupiedLayout.multiplicity m c) (k*(name m c).natAbs)
      (fugacity (name m c) rPos rNeg) := by
  rw [D4FluxAllStrataRefinedTrace.trace,trace_stacks]
  simp [assembledStrata,flavor,List.map_ofFn,List.prod_ofFn,Function.comp_def]
theorem unrefined {N:ℕ} (k:ℕ) (m:Flux N):
    LinearMap.trace ℂ (sector (blocks k (assembledStrata m))) (action _ (parameters k 1 1 (assembledStrata m)))=
    (∏c:Fin (count m),(D4FluxCanonicalOccupiedLayout.multiplicity m c+k*(name m c).natAbs).choose (D4FluxCanonicalOccupiedLayout.multiplicity m c):ℕ) := by
  rw [character];simp [fugacity,D4FluxAnyRankFlavorCharacter.unrefined,Nat.cast_prod]
theorem lowest {N:ℕ} (k:ℕ) (m:Flux N):
    D4FluxAllRankSignedIndexGround.indexDegree4 m (D4FluxSignedIndexGroundWitness.witness k m)=
      2*k*∑c,(D4FluxCanonicalOccupiedLayout.multiplicity m c:ℤ)*|name m c| := by
  rw [D4FluxSignedIndexGroundWitness.ground,sum_over_values m (fun x=>|x|)]
end AdS4CFT3.D4FluxSignedGroundCharacter
#print axioms AdS4CFT3.D4FluxSignedGroundCharacter.character
#print axioms AdS4CFT3.D4FluxSignedGroundCharacter.occupations
