import AdS4CFT3.M2CherednikSphericalCriterion
/-! # Finite-N spherical PBW as a genuine invariant phase-space polynomial
A physical endomorphism is encoded by one polynomial in y with
coefficients in C[x]. Simultaneous color permutations are compulsory.
No choice of generators of the invariant ring, no generic FI assumption
and no passage to the regular quotient is needed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (averaged compressed relabel)
variable {N:ℕ}
abbrev Phase (N:ℕ):=MvPolynomial (Fin N) (State N)
def phaseData (A:Coefficients N):Phase N:=.ofCoeff (A.curry 1)

def uniform (P:Phase N):Coefficients N where
  toFun u:=P.coeff u.2
  support:=univ ×ˢ P.support
  mem_support_toFun u:=by simp

def phaseInvariant (P:Phase N):Prop:=∀g:Group N,∀b:Exponent N,
  P.coeff (transported g b)=relabel g (P.coeff b)

theorem recover_polynomial (P:Phase N):phaseData (uniform P)=P:=by
  apply MvPolynomial.ext;intro b;rfl

theorem recover_saturated (A:Coefficients N)(h:saturated A):
    uniform (phaseData A)=A:=by
  apply Finsupp.ext;rintro ⟨g,b⟩;exact (h g b).symm

theorem uniform_injective:Function.Injective (uniform (N:=N)):=by
  intro P Q e;rw [←recover_polynomial P,←recover_polynomial Q,e]

theorem uniform_saturated (P:Phase N):saturated (uniform P):=fun _ _=>rfl

def phaseQuantize (c:ℂ)(P:Phase N):Op N:=normalAction N c (uniform P)

/-- Coefficients here are uniform per terminal Weyl permutation. To obtain the
usual symmetrizer normalization, divide the input polynomial by |S_N|. -/
theorem classify_spherical (c:ℂ)(T:Op N):
    T∈cherednikImage N c ∧ compressed T=T ↔
    ∃!P:Phase N,phaseInvariant P ∧ phaseQuantize c P=T:=by
  constructor
  · rintro ⟨inside,fixed⟩
    obtain ⟨A,eq,_⟩:=(complete_operator_pbw c T).mp inside
    rw [←eq] at fixed
    obtain ⟨sat,simul⟩:=(physical_pbw_criterion c A).mp fixed
    refine ⟨phaseData A,⟨simul,?_⟩,?_⟩
    · unfold phaseQuantize;rw [recover_saturated A sat,eq]
    · rintro Q ⟨_,q⟩;apply uniform_injective
      rw [recover_saturated A sat]
      exact faithful_normal_order c (q.trans eq.symm)
  · rintro ⟨P,⟨inv,eq⟩,_⟩
    rw [←eq]
    exact ⟨ordered_implies_generated c ⟨_,rfl⟩,
      (physical_pbw_criterion c (uniform P)).mpr ⟨uniform_saturated P,inv⟩⟩

theorem physical_states_distinguish {T U:Op N}(hT:compressed T=T)(hU:compressed U=U):
    (∀F:State N,F.IsSymmetric→T F=U F) ↔ T=U:=by
  constructor
  · intro equality
    have ht:=fixed_right_average T ((compressed_iff_bifixed T).mp hT).1
    have hu:=fixed_right_average U ((compressed_iff_bifixed U).mp hU).1
    apply LinearMap.ext;intro F
    calc T F=(T*averaged N) F:=by rw [ht]
         _=U (averaged N F):=equality _ (M2DunklFinite.averaging_is_symmetric F)
         _=(U*averaged N) F:=rfl
         _=U F:=by rw [hu]
  · rintro rfl F _;rfl

/-- The all-rank PBW uniqueness remains valid on physical bosonic states
alone, despite the failure of individual terminal Weyl labels there. -/
theorem symmetric_states_separate_phase (c:ℂ)(P Q:Phase N)
    (p:phaseInvariant P)(q:phaseInvariant Q):
    (∀F:State N,F.IsSymmetric→phaseQuantize c P F=phaseQuantize c Q F) ↔ P=Q:=by
  have hp:compressed (phaseQuantize c P)=phaseQuantize c P:=
    (physical_pbw_criterion c _).mpr ⟨uniform_saturated P,p⟩
  have hq:compressed (phaseQuantize c Q)=phaseQuantize c Q:=
    (physical_pbw_criterion c _).mpr ⟨uniform_saturated Q,q⟩
  rw [physical_states_distinguish hp hq]
  exact ((faithful_normal_order c).comp uniform_injective).eq_iff

#print axioms classify_spherical
#print axioms physical_states_distinguish
end AdS4CFT3.M2CherednikPBW
