import AdS4CFT3.TwistedABJMQuotientWeylOrbits
import AdS4CFT3.TwistedABJMPhysicalWeylExtension
/-! # Active physical Bethe orbits are precisely nonsingular quotient zeros
For a true regular distinct-root vacuum all matter and Cartan
factors are nonzero. The exact physical universal genus-three
handle is therefore nonzero iff the symmetric quotient
coefficient Jacobian is invertible. Independent Weyl permutation
classes of these active original vacua are canonically equivalent
to the regular nonsingular zeros of the explicit 2N-component
monic remainder system. This is a finite physical orbit chart,
not a statement of orbit dominance or a large-N limit. -/
noncomputable section
open scoped Classical Polynomial Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial Matrix
variable {N:ℕ}

theorem actual_chiralNumerator_nonzero {Y:Flavors}{z:CoeffPoint N}
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    chiralNumerator Y (lowerTuple z) (upperTuple z)≠0:=by
  unfold chiralNumerator
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j _
  have E:fourChirals Y (lowerTuple z i) (upperTuple z j)=
      edgeNum Y (lowerTuple z i) (upperTuple z j)*edgeDen Y (lowerTuple z i) (upperTuple z j):=by
    unfold fourChirals edgeNum edgeDen;ring
  rw [E]
  exact mul_ne_zero (regular_homogeneous_edge (R.1 i) (R.2.2 i j)).1
    (regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2

theorem extended_handle_nonzero_iff_quotient_det {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)
    {z:CoeffPoint N}(R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    extendedWeylHandle k τ Y z≠0↔(quotientJacobian k τ Y (coefficientMap z)).det≠0:=by
  constructor
  · intro H D
    apply H
    simp [extendedWeylHandle,D]
  · intro D
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (ny _) (ny _))) D)))
      (actual_chiralNumerator_nonzero R))
      (pow_ne_zero _ (prod_ne_zero_iff.mpr (fun u _=>genuine_denominator_rows_nonzero R u)))

theorem actual_handle_nonzero_iff_quotient_det {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    {z:CoeffPoint N}(H:OriginalRegularVacuum k τ Y z):
    handleElement k τ Y (lowerTuple z) (upperTuple z)≠0↔
      (quotientJacobian k τ Y (coefficientMap z)).det≠0:=by
  obtain ⟨X,Z,R,S⟩:=H
  rw [true_genus_three_handle_quotient ny B z X Z R S]
  exact extended_handle_nonzero_iff_quotient_det ny R

def ActiveOriginalVacuum(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):Prop:=
  OriginalRegularVacuum k τ Y z∧handleElement k τ Y (lowerTuple z) (upperTuple z)≠0

def ActiveQuotientVacuum(k:ℕ)(τ:ℂ)(Y:Flavors)(c:CoeffPoint N):Prop:=
  RegularQuotientVacuum k τ Y c∧(quotientJacobian k τ Y c).det≠0

abbrev ActiveOriginalPoint(N k:ℕ)(τ:ℂ)(Y:Flavors):={z:CoeffPoint N//ActiveOriginalVacuum k τ Y z}
abbrev ActiveQuotientPoint(N k:ℕ)(τ:ℂ)(Y:Flavors):={c:CoeffPoint N//ActiveQuotientVacuum k τ Y c}

def activeWeylSetoid (N k:ℕ)(τ:ℂ)(Y:Flavors):Setoid (ActiveOriginalPoint N k τ Y):=
  Setoid.ker (fun z=>coefficientMap z.val)

theorem activeWeylSetoid_is_original_permutation {k:ℕ}{τ:ℂ}{Y:Flavors}
    (z w:ActiveOriginalPoint N k τ Y):
    (activeWeylSetoid N k τ Y).r z w↔WeylEquivalent z.val w.val:=
  coefficientMap_equal_iff_Weyl z.property.1.1 z.property.1.2.1

theorem activeOriginal_to_quotient {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:ActiveOriginalPoint N k τ Y):
    ActiveQuotientVacuum k τ Y (coefficientMap z.val):=by
  obtain ⟨H,NZ⟩:=z.property
  exact ⟨(true_finite_Weyl_quotient_surjects ny B (coefficientMap z.val)).mpr ⟨z.val,H,rfl⟩,
    (actual_handle_nonzero_iff_quotient_det ny B H).mp NZ⟩

theorem activeQuotient_realized {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (c:ActiveQuotientPoint N k τ Y):∃z:ActiveOriginalPoint N k τ Y,coefficientMap z.val=c.val:=by
  obtain ⟨H,D⟩:=c.property
  obtain ⟨z,R,E⟩:=(true_finite_Weyl_quotient_surjects ny B c.val).mp H
  have NZ:handleElement k τ Y (lowerTuple z) (upperTuple z)≠0:=
    (actual_handle_nonzero_iff_quotient_det ny B R).mpr (by rw [E];exact D)
  exact ⟨⟨z,R,NZ⟩,E⟩

def activeWeylToQuotient {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    Quotient (activeWeylSetoid N k τ Y)→ActiveQuotientPoint N k τ Y:=
  Quotient.lift (fun z=>⟨coefficientMap z.val,activeOriginal_to_quotient ny B z⟩)
    (fun z w H=>Subtype.ext H)

theorem activeWeylToQuotient_bijective {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    Function.Bijective (activeWeylToQuotient (N:=N) ny B (k:=k) (τ:=τ)):={ 
  left:=by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro z w E
    apply Quotient.sound
    exact congrArg Subtype.val E
  right:=by
    intro c
    obtain ⟨z,E⟩:=activeQuotient_realized ny B c
    exact ⟨Quotient.mk _ z,Subtype.ext E⟩
}

def actualActiveWeylQuotientEquiv {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    Quotient (activeWeylSetoid N k τ Y)≃ActiveQuotientPoint N k τ Y:=
  Equiv.ofBijective (activeWeylToQuotient ny B) (activeWeylToQuotient_bijective ny B)

#print axioms actualActiveWeylQuotientEquiv
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
