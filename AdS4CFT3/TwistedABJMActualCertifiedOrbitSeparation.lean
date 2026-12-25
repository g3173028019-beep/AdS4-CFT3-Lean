import AdS4CFT3.TwistedABJMActualAllGenusRootPressureTransfer
/-! # Separation of certified actual original Weyl orbits

Nearby-root uniqueness in one labelled log ball is not uniqueness of
a Weyl orbit between different candidate balls. A sufficient computable
criterion is: for every pair of lower/upper permutations, some real
radial coordinate of the two centers differs by strictly more than the
sum of their correction radii. Then no actual roots in these two
log balls have the same unordered pair of node root multisets.

This allows multiple separately certified candidates to be counted
as genuinely different active original Bethe orbits without
overcounting their permutations or different logarithmic lifts.
It is sufficient, not necessary (pure angular separation is allowed
by the physical problem). A lower bound on positive absolute
spectral budget from these orbits does not control the signed sum.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Set Metric
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualRadialWeylSeparatedCenters(l l':CoeffPoint N)(h h':ℝ):Prop:=
  ∀ex ey:Equiv.Perm (Fin N),
    (∃i:Fin N,h+h' < |(l (.inl i)).re-(l' (.inl (ex i))).re|)∨
    (∃j:Fin N,h+h' < |(l (.inr j)).re-(l' (.inr (ey j))).re|)

theorem actual_exp_log_equal_radial_equal {x y:ℂ}(E:Complex.exp x=Complex.exp y):
    x.re=y.re:=by
  have H:=congrArg norm E
  rw [Complex.norm_exp,Complex.norm_exp] at H
  exact Real.exp_injective H

theorem actual_log_coordinate_radial_displacement(l w:CoeffPoint N){h:ℝ}
    (W:w∈closedBall l h)(u:CoeffIndex N):
    |(l u).re-(w u).re|≤h:=by
  have E:‖w-l‖≤h:=by rw [←dist_eq_norm];exact W
  rw [abs_sub_comm,←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm (w-l) u).trans E)

theorem actual_radially_separated_log_roots_not_weyl(l l' w w':CoeffPoint N)
    {h h':ℝ}(W:w∈closedBall l h)(W':w'∈closedBall l' h')
    (S:actualRadialWeylSeparatedCenters l l' h h'):
    ¬WeylEquivalent (actualExpCartanLogPoint w) (actualExpCartanLogPoint w'):=by
  rintro ⟨ex,ey,L,U⟩
  have R(a b:CoeffIndex N)(E:Complex.exp (w a)=Complex.exp (w' b)):
      |(l a).re-(l' b).re|≤h+h':=by
    have C:=actual_exp_log_equal_radial_equal E
    have A:=actual_log_coordinate_radial_displacement l w W a
    have B:=actual_log_coordinate_radial_displacement l' w' W' b
    rw [C] at A
    have T:|(l a).re-(l' b).re|≤|(l a).re-(w' b).re|+|(l' b).re-(w' b).re|:=by
      rw [show (l a).re-(l' b).re=((l a).re-(w' b).re)-((l' b).re-(w' b).re) by ring]
      exact abs_sub _ _
    exact T.trans (add_le_add A B)
  rcases S ex ey with ⟨i,F⟩|⟨j,F⟩
  · exact (not_lt_of_ge (R (.inl i) (.inl (ex i)) (congrFun L i))) F
  · exact (not_lt_of_ge (R (.inr j) (.inr (ey j)) (congrFun U j))) F

def actualCertifiedOrbit {I:Type*}(w:I→CoeffPoint N)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))(a:I):
    Quotient (activeWeylSetoid N k τ Y):=
  Quotient.mk _ ⟨actualExpCartanLogPoint (w a),V a⟩

theorem actual_certified_family_distinct_orbits {I:Type*}(l w:I→CoeffPoint N)(h:I→ℝ)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))
    (W:∀a,w a∈closedBall (l a) (h a))
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b)):
    Function.Injective (actualCertifiedOrbit w V):=by
  intro a b E
  by_contra ne
  have F:=Quotient.exact E
  have G:WeylEquivalent (actualExpCartanLogPoint (w a)) (actualExpCartanLogPoint (w b)):=
    (activeWeylSetoid_is_original_permutation
      (⟨actualExpCartanLogPoint (w a),V a⟩:ActiveOriginalPoint N k τ Y)
      (⟨actualExpCartanLogPoint (w b),V b⟩:ActiveOriginalPoint N k τ Y)).mp F
  exact actual_radially_separated_log_roots_not_weyl (l a) (l b) (w a) (w b) (W a) (W b) (S a b ne) G

theorem actual_certified_family_quotient_count {I:Type*}[Fintype I](l w:I→CoeffPoint N)(h:I→ℝ)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))
    (W:∀a,w a∈closedBall (l a) (h a))
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b))
    (ny:∀a,Y a≠0)(Bal:balanced Y):
    Fintype.card I≤Nat.card (ActiveQuotientPoint N k τ Y):=by
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  let f:=fun a:I=>actualActiveWeylQuotientEquiv ny Bal (actualCertifiedOrbit w V a)
  have F:Function.Injective f:=(actualActiveWeylQuotientEquiv ny Bal).injective.comp
    (actual_certified_family_distinct_orbits l w h V W S)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f F

theorem actual_certified_family_absolute_weight_lower_bound {I:Type*}[Fintype I]
    (l w:I→CoeffPoint N)(h:I→ℝ)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))
    (W:∀a,w a∈closedBall (l a) (h a))
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(Bal:balanced Y):
    letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
    (∑a:I,‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))‖)≤
      ∑v:ActiveQuotientPoint N k τ Y,‖quotientOrbitalWeight g n ny Bal H v‖:=by
  classical
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  let f:=fun a:I=>actualActiveWeylQuotientEquiv ny Bal (actualCertifiedOrbit w V a)
  have F:Function.Injective f:=(actualActiveWeylQuotientEquiv ny Bal).injective.comp
    (actual_certified_family_distinct_orbits l w h V W S)
  have E(a:I):rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))=
    quotientOrbitalWeight g n ny Bal H (f a):=
    physicalWeylOrbitalWeight_eq_quotient g n Bn ny Bal H (actualCertifiedOrbit w V a)
  simp_rw [E]
  rw [←Finset.sum_image (g:=f) (f:=fun v=>‖quotientOrbitalWeight g n ny Bal H v‖)
    (fun _ _ _ _ eq=>F eq)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>norm_nonneg _)

#print axioms actual_certified_family_distinct_orbits
#print axioms actual_certified_family_absolute_weight_lower_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
