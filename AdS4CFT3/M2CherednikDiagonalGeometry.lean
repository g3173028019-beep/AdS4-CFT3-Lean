import AdS4CFT3.M2CherednikSphericalPBW
/-! # Identifying the PBW labels with functions on Sym^N(C²)
We connect the coefficientwise diagonal action to the ordinary invariant
polynomial ring and to joint evaluation at positions and momenta. The
carrier is independent of c; its quantized product is not asserted equal
to the pointwise product except on the associated graded. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (relabel)
variable {N:ℕ}

def diagonal (g:Group N)(P:Phase N):Phase N:=
  MvPolynomial.rename g (MvPolynomial.map (relabel g).toRingHom P)
def phaseValue (P:Phase N)(x y:Position N):ℂ:=
  MvPolynomial.eval₂ (MvPolynomial.eval x) y P

theorem diagonal_coefficient (g:Group N)(P:Phase N)(b:Exponent N):
    (diagonal g P).coeff (transported g b)=relabel g (P.coeff b):=by
  rw [transport_is_rename]
  change (MvPolynomial.rename g (MvPolynomial.map (relabel g).toRingHom P)).coeff
    (Finsupp.equivMapDomain g b)=_
  rw [Finsupp.equivMapDomain_eq_mapDomain,MvPolynomial.coeff_rename_mapDomain _ g.injective,
    MvPolynomial.coeff_map];rfl

theorem invariant_iff_polynomial_fixed (P:Phase N):
    phaseInvariant P ↔ ∀g:Group N,diagonal g P=P:=by
  constructor
  · intro h g;apply MvPolynomial.ext;intro b
    obtain ⟨d,e⟩:=(momentumPerm g).surjective b
    rw [←e,←transport_is_rename,diagonal_coefficient,h]
  · intro h g b;rw [←diagonal_coefficient,h]

theorem diagonal_add (g:Group N)(P Q:Phase N):diagonal g (P+Q)=diagonal g P+diagonal g Q:=by
  simp [diagonal]

theorem diagonal_mul (g:Group N)(P Q:Phase N):diagonal g (P*Q)=diagonal g P*diagonal g Q:=by
  simp [diagonal]

theorem geometric_observables_closed (P Q:Phase N)(a:phaseInvariant P)(b:phaseInvariant Q):
    phaseInvariant (P+Q)∧phaseInvariant (P*Q):=by
  have hp:=(invariant_iff_polynomial_fixed P).mp a
  have hq:=(invariant_iff_polynomial_fixed Q).mp b
  constructor <;>apply (invariant_iff_polynomial_fixed _).mpr <;>intro g
  · rw [diagonal_add,hp,hq]
  · rw [diagonal_mul,hp,hq]

theorem same_all_phase_points (P Q:Phase N)(h:∀x y,phaseValue P x y=phaseValue Q x y):P=Q:=by
  apply MvPolynomial.ext;intro b
  apply MvPolynomial.funext;intro x
  have q:MvPolynomial.map (MvPolynomial.eval x) P=MvPolynomial.map (MvPolynomial.eval x) Q:=by
    apply MvPolynomial.funext;intro y
    simpa [phaseValue,MvPolynomial.eval_map] using h x y
  have e:=congrArg (fun R:State N=>R.coeff b) q
  simpa only [MvPolynomial.coeff_map] using e

theorem physical_classification_geometric (c:ℂ)(T:Op N):
    T∈cherednikImage N c ∧ M2DunklFinite.compressed T=T ↔
    ∃!P:Phase N,(∀g:Group N,diagonal g P=P) ∧ phaseQuantize c P=T:=by
  simp_rw [←invariant_iff_polynomial_fixed]
  exact classify_spherical c T

#print axioms physical_classification_geometric
end AdS4CFT3.M2CherednikPBW
