import AdS4CFT3.TwistedABJMActualCertifiedFamilySignedCompetition
/-! # Spectrum completeness from a certified family saturating the true torus count

The actual finite active zero-flux genus-one quotient index is exactly
the cardinality of the genuine nonsingular quotient spectrum, since
each physical representative weight is one. A pairwise certified
distinct family whose cardinality equals this independent count
therefore exhausts the active Weyl spectrum. Its omitted active
absolute budget is zero for every fixed genus and balanced flux.

This is a useful *sufficient completeness certificate*: it requires
an independent exact torus count (or equivalent cardinal input),
not a numerical impression that every saddle has been found.
It does not claim singular nonregular sectors are included in the
active index.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_zero_flux_quotient_torus_counts (ny:∀a,Y a≠0)(Bal:balanced Y)(H:Flavors):
    quotientActiveAllGenusIndex 1 (fun _=>0) N k τ ny Bal H=
      (Nat.card (ActiveQuotientPoint N k τ Y):ℂ):=by
  unfold quotientActiveAllGenusIndex
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  simp [quotientOrbitalWeight,rootRepresentativeWeight,actualAllGenusLiftedTerm,Nat.card_eq_fintype_card]

theorem actual_certified_family_torus_saturation_surjective {I:Type*}[Fintype I]
    (l w:I→CoeffPoint N)(h:I→ℝ)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))
    (W:∀a,w a∈Metric.closedBall (l a) (h a))
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b))
    (ny:∀a,Y a≠0)(Bal:balanced Y)
    (Count:quotientActiveAllGenusIndex 1 (fun _=>0) N k τ ny Bal H=(Fintype.card I:ℂ)):
    Function.Surjective (actualCertifiedQuotientPoint ny Bal w V):=by
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  have E:=actual_zero_flux_quotient_torus_counts (N:=N) (k:=k) (τ:=τ) ny Bal H
  rw [Count] at E
  have F:Fintype.card I=Nat.card (ActiveQuotientPoint N k τ Y):=by exact_mod_cast E
  rw [Nat.card_eq_fintype_card] at F
  exact ((Fintype.bijective_iff_injective_and_card (actualCertifiedQuotientPoint ny Bal w V)).mpr
    ⟨actual_certified_quotient_point_injective l w h V W S ny Bal,F⟩).2

theorem actual_certified_family_torus_saturation_omitted_zero {I:Type*}[Fintype I]
    (l w:I→CoeffPoint N)(h:I→ℝ)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))
    (W:∀a,w a∈Metric.closedBall (l a) (h a))
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b))
    (ny:∀a,Y a≠0)(Bal:balanced Y)
    (Count:quotientActiveAllGenusIndex 1 (fun _=>0) N k τ ny Bal H=(Fintype.card I:ℂ))
    (g:ℕ)(n:Fin 4→ℤ):
    actualCertifiedOmittedAbsoluteBudget g n ny Bal H w V=0:=by
  classical
  have E:=actual_certified_family_torus_saturation_surjective l w h V W S ny Bal Count
  unfold actualCertifiedOmittedAbsoluteBudget
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  have F:(univ:Finset I).image (actualCertifiedQuotientPoint ny Bal w V)=univ:=by
    ext v
    constructor
    · intro _;exact mem_univ _
    · intro _
      obtain ⟨a,ha⟩:=E v
      exact mem_image.mpr ⟨a,mem_univ _,ha⟩
  rw [F,sdiff_self]; simp

theorem actual_certified_torus_complete_signed_lower_bound {I:Type*}[Fintype I]
    (l w:I→CoeffPoint N)(h:I→ℝ)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))
    (W:∀a,w a∈Metric.closedBall (l a) (h a))
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(Bal:balanced Y)
    (Count:quotientActiveAllGenusIndex 1 (fun _=>0) N k τ ny Bal H=(Fintype.card I:ℂ))
    {ε γ:ℝ}
    (Err:∀a,‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))-
        rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))‖≤
      ε*‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))‖)
    (Phase:γ*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l≤
      ‖actualCertifiedCandidateSum g n k τ Y H l‖):
    (γ-ε)*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l≤
      ‖originalActiveAllGenusIndex g n Bn N k τ ny Bal H‖:=by
  have O:=actual_certified_family_torus_saturation_omitted_zero l w h V W S ny Bal Count g n
  simpa only [sub_zero] using actual_certified_signed_index_lower_bound l w h V W S g n Bn ny Bal
    (θ:=0) Err (by rw [O,zero_mul]) Phase

#print axioms actual_certified_family_torus_saturation_omitted_zero
#print axioms actual_certified_torus_complete_signed_lower_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
