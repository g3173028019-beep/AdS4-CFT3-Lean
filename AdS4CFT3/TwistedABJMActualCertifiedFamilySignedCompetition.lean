import AdS4CFT3.TwistedABJMActualCertifiedOrbitSeparation
/-! # Genuine candidate family signed-sum transfer and omitted-vacuum budget

Use separately certified, proven-distinct actual Weyl orbits.
The complete original fixed-g balanced-flux index equals the actual
quotient sum. Split that exact sum into the selected certified family
and its complement. For corresponding genuine original candidate
weights C_a and actual corrected weights W_a,
  |Z−Σ C_a|≤Σ|W_a−C_a|+Σ_omitted |W_c|.
If every corrected complex weight differs relatively by ≤ε, the
candidate absolute sum A=Σ|C_a| is known, and omitted absolute
budget B is bounded, then
  |Z|≥|Σ C_a|−εA−B.
A candidate phase coherence floor γ A yields a positive lower margin
provided ε+B/A<γ. This precisely isolates the remaining full signed
competition hypothesis; no entropy or positive-weight approximation
is substituted for the actual complex index.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualCertifiedQuotientPoint {I:Type*}(ny:∀a,Y a≠0)(Bal:balanced Y)
    (w:I→CoeffPoint N)(V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))(a:I):
    ActiveQuotientPoint N k τ Y:=
  actualActiveWeylQuotientEquiv ny Bal (actualCertifiedOrbit w V a)

def actualCertifiedCandidateSum {I:Type*}[Fintype I]
    (g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(Y H:Flavors)(l:I→CoeffPoint N):ℂ:=
  ∑a:I,rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))

def actualCertifiedCandidateAbsoluteBudget {I:Type*}[Fintype I]
    (g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(Y H:Flavors)(l:I→CoeffPoint N):ℝ:=
  ∑a:I,‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))‖

def actualCertifiedOmittedAbsoluteBudget {I:Type*}[Fintype I]
    (g:ℕ)(n:Fin 4→ℤ)(ny:∀a,Y a≠0)(Bal:balanced Y)(H:Flavors)
    (w:I→CoeffPoint N)(V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a))):ℝ:=
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  ∑v∈(univ:Finset (ActiveQuotientPoint N k τ Y)) \
    (univ:Finset I).image (actualCertifiedQuotientPoint ny Bal w V),
    ‖quotientOrbitalWeight g n ny Bal H v‖

theorem actual_certified_quotient_point_injective {I:Type*}(l w:I→CoeffPoint N)(h:I→ℝ)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))
    (W:∀a,w a∈Metric.closedBall (l a) (h a))
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b))
    (ny:∀a,Y a≠0)(Bal:balanced Y):Function.Injective (actualCertifiedQuotientPoint ny Bal w V):=
  (actualActiveWeylQuotientEquiv ny Bal).injective.comp (actual_certified_family_distinct_orbits l w h V W S)

theorem actual_certified_original_index_error_bound {I:Type*}[Fintype I]
    (l w:I→CoeffPoint N)(h:I→ℝ)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))
    (W:∀a,w a∈Metric.closedBall (l a) (h a))
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(Bal:balanced Y):
    ‖originalActiveAllGenusIndex g n Bn N k τ ny Bal H-actualCertifiedCandidateSum g n k τ Y H l‖≤
      (∑a:I,‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))-
        rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))‖)+
      actualCertifiedOmittedAbsoluteBudget g n ny Bal H w V:=by
  classical
  rw [original_active_all_genus_sum_is_quotient g n Bn N k τ ny Bal H]
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  let f:=actualCertifiedQuotientPoint ny Bal w V
  let s:Finset (ActiveQuotientPoint N k τ Y):=(univ:Finset I).image f
  let F(v:ActiveQuotientPoint N k τ Y):ℂ:=quotientOrbitalWeight g n ny Bal H v
  let G(a:I):ℂ:=rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))
  let W'(a:I):ℂ:=rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))
  have fi:=actual_certified_quotient_point_injective l w h V W S ny Bal
  have E(a:I):W' a=F (f a):=
    physicalWeylOrbitalWeight_eq_quotient g n Bn ny Bal H (actualCertifiedOrbit w V a)
  have S0:s⊆(univ:Finset (ActiveQuotientPoint N k τ Y)):=subset_univ _
  have Sum:(∑v∈s,F v)=∑a:I,W' a:=by
    rw [show s=(univ:Finset I).image f from rfl,Finset.sum_image (fun _ _ _ _ eq=>fi eq)]
    exact sum_congr rfl (fun a _=>(E a).symm)
  have decomp:(∑v:ActiveQuotientPoint N k τ Y,F v)=
      (∑a:I,W' a)+(∑v∈(univ:Finset (ActiveQuotientPoint N k τ Y))\s,F v):=by
    rw [←Sum,add_comm,sum_sdiff S0]
  change ‖(∑v:ActiveQuotientPoint N k τ Y,F v)-(∑a:I,G a)‖≤
    (∑a:I,‖W' a-G a‖)+(∑v∈(univ:Finset (ActiveQuotientPoint N k τ Y))\s,‖F v‖)
  rw [decomp,show ((∑a:I,W' a)+(∑v∈(univ:Finset (ActiveQuotientPoint N k τ Y))\s,F v))-(∑a:I,G a)=
    ((∑a:I,W' a)-(∑a:I,G a))+(∑v∈(univ:Finset (ActiveQuotientPoint N k τ Y))\s,F v) by abel,
    ←sum_sub_distrib]
  exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))

theorem actual_certified_signed_index_lower_bound {I:Type*}[Fintype I]
    (l w:I→CoeffPoint N)(h:I→ℝ)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))
    (W:∀a,w a∈Metric.closedBall (l a) (h a))
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(Bal:balanced Y){ε γ θ:ℝ}
    (Err:∀a,‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))-
        rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))‖≤
      ε*‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))‖)
    (Omit:actualCertifiedOmittedAbsoluteBudget g n ny Bal H w V≤
      θ*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l)
    (Phase:γ*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l≤
      ‖actualCertifiedCandidateSum g n k τ Y H l‖):
    (γ-ε-θ)*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l≤
      ‖originalActiveAllGenusIndex g n Bn N k τ ny Bal H‖:=by
  let Z:=originalActiveAllGenusIndex g n Bn N k τ ny Bal H
  let C:=actualCertifiedCandidateSum g n k τ Y H l
  let A:=actualCertifiedCandidateAbsoluteBudget g n k τ Y H l
  have E:=actual_certified_original_index_error_bound l w h V W S g n Bn ny Bal (H:=H)
  have F:(∑a:I,‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))-
      rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))‖)≤ε*A:=by
    unfold A actualCertifiedCandidateAbsoluteBudget
    rw [mul_sum]
    exact sum_le_sum fun a _=>Err a
  have T:‖Z-C‖≤ε*A+θ*A:=E.trans (add_le_add F Omit)
  have U:‖C‖≤‖Z‖+‖Z-C‖:=by
    have G:=norm_sub_le Z (Z-C)
    simpa only [sub_sub_cancel] using G
  change (γ-ε-θ)*A≤‖Z‖
  change γ*A≤‖C‖ at Phase
  linarith

#print axioms actual_certified_original_index_error_bound
#print axioms actual_certified_signed_index_lower_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
