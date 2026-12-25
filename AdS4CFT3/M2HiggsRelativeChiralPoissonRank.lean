import AdS4CFT3.M2HiggsCollisionCentering
/-! # Collision ranks of the actual center-removed Higgs chiral ring
Here both the test operators and the measured operators belong to the
physical relative factor. The proof does not simply delete center
coordinates from the larger ring and count: we prove every relative
cotangent direction can still be realized by a relative operator. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}[NeZero N]

theorem physical_relative_pairing_projector (h:ℂ)(F G:relativeRing N):
    braneBracket (C h) 0 F.val G.val=projectCenter N (braneBracket (C h) (rho N) F.val G.val):=by
  have eq:=relative_poisson_projection h F.val G.val
  rw [F.property.2,G.property.2] at eq;exact eq

theorem physical_relative_bracket_closed (h:ℂ)(F G:relativeRing N):
    braneBracket (C h) 0 F.val G.val∈relativeRing N:=by
  constructor
  · change braneBracket (C h) 0 F.val G.val∈invariantRing N
    simpa only [map_zero] using closed_on_physical_ring h 0 F.property.1 G.property.1
  · change projectCenter N (braneBracket (C h) 0 F.val G.val)=braneBracket (C h) 0 F.val G.val
    rw [physical_relative_pairing_projector h F G,projection_idempotent]

theorem true_pairing_independent_of_center (u:configuration N)(h:ℂ)(F G:relativeRing N):
    MvPolynomial.eval u (braneBracket (C h) 0 F.val G.val)=
    MvPolynomial.eval (centeredPosition u) (braneBracket (C h) 0 F.val G.val):=by
  have fix:= (physical_relative_bracket_closed h F G).2
  exact (congrArg (MvPolynomial.eval u) fix).symm.trans (eval_centering u _)

theorem relative_probe_at_center (u:configuration N)(hz:zeroBarycenter u)
    (h:ℂ)(F:relativeRing N)(T:invariantRing N):
    MvPolynomial.eval u (braneBracket (C h) 0 F.val (relativeOperator T).val)=
    MvPolynomial.eval u (braneBracket (C h) (rho N) F.val T.val):=by
  change MvPolynomial.eval u (braneBracket (C h) 0 F.val (projectCenter N T.val))=_
  have eq:=relative_poisson_projection h F.val T.val
  have f:projectCenter N F.val=F.val:=F.property.2
  rw [f] at eq
  rw [eq,centered_evaluation u hz]

def unmeasurableRelative (u:configuration N)(h:ℂ)(F:relativeRing N):Prop:=
  ∀T:relativeRing N,MvPolynomial.eval u (braneBracket (C h) 0 F.val T.val)=0

theorem true_relative_radical (u:configuration N)(h:ℂ)(hn:h≠0)(F:relativeRing N):
    unmeasurableRelative u h F ↔ F∈LinearMap.ker (trueRelativeSlope u):=by
  let v:=centeredPosition u
  have cent:zeroBarycenter v:=centered_really_has_zero_center u
  change unmeasurableRelative u h F ↔ includeRelative N F∈LinearMap.ker (slopeDifference v (baseCluster v))
  rw [←relative_kernel_at v _ h hn]
  constructor
  · intro null T
    change MvPolynomial.eval v (braneBracket (C h) (rho N) F.val T.val)=0
    rw [←relative_probe_at_center v cent h F T,←true_pairing_independent_of_center u]
    exact null (relativeOperator T)
  · intro null T
    rw [true_pairing_independent_of_center u]
    have fix:(relativeOperator (includeRelative N T)).val=T.val:=T.property.2
    rw [←fix,relative_probe_at_center v cent h F (includeRelative N T)]
    exact null (includeRelative N T)

def physicalRelativeNull (u:configuration N)(h:ℂ)(hn:h≠0):Submodule ℂ (relativeRing N) where
  carrier:={F|unmeasurableRelative u h F}
  zero_mem':=(true_relative_radical u h hn 0).mpr (Submodule.zero_mem _)
  add_mem':=fun a b=>(true_relative_radical u h hn _).mpr
    (Submodule.add_mem _ ((true_relative_radical u h hn _).mp a) ((true_relative_radical u h hn _).mp b))
  smul_mem':=fun c _ a=>(true_relative_radical u h hn _).mpr
    (Submodule.smul_mem _ c ((true_relative_radical u h hn _).mp a))

theorem true_relative_rank (u:configuration N)(h:ℂ)(hn:h≠0):
    Module.finrank ℂ ((relativeRing N) ⧸ physicalRelativeNull u h hn)=2*((occupied u).card-1):=by
  have sub:physicalRelativeNull u h hn=LinearMap.ker (trueRelativeSlope u):=by
    ext P;exact true_relative_radical u h hn P
  rw [sub,LinearEquiv.finrank_eq ((trueRelativeSlope u).quotKerEquivOfSurjective
    (surjective_true_relative_slope u)),relative_covector_dimension,centering_preserves_cluster_count]

/-- Complete k=1 result at a finite-rank point. The planes removed
from the physical ring are exactly the freely translating brane pair.
It is not asserted that the scheme's Zariski tangent has this rank. -/
theorem full_and_interacting_ranks (u:configuration N)(h:ℂ)(hn:h≠0):
    Module.finrank ℂ ((invariantRing N) ⧸ fullNullSpace u h hn)=2*(occupied u).card ∧
    Module.finrank ℂ ((relativeRing N) ⧸ physicalRelativeNull u h hn)=2*((occupied u).card-1):=
  ⟨physical_poisson_rank u h hn,true_relative_rank u h hn⟩

#print axioms physical_relative_bracket_closed
#print axioms full_and_interacting_ranks
end AdS4CFT3.M2HiggsMixedTrace

