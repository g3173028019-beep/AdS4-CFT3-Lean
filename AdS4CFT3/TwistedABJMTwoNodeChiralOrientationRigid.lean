import AdS4CFT3.TwistedABJMGenericPrincipalMonomialRigidity
import AdS4CFT3.TwistedABJMPrincipalDoubletDistinctness
/-! # At fixed two-node values a given chiral orientation determines one holonomy

The actual numerator and denominator have two factors each. For
one upper holonomy joined by a zero to one lower holonomy and
a pole to another, their ratio is a mixed chemical product.
On the generic positive principal chamber the four mixed
products are distinct. Therefore any second upper holonomy
having the same pair of oriented incidences must be equal to
the first. The analogous exact statement for two upper values
holds, independent of rank, level or deformation rates. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

def CrossProductsDistinct(Y:Flavors):Prop :=
  ∀a b c d:Bool,
    Y (if a then 1 else 0)*Y (if b then 3 else 2)=
      Y (if c then 1 else 0)*Y (if d then 3 else 2)→a=c∧b=d

theorem mixed_products_distinct_of_rigidity {Y:Flavors}
    (ny:∀a,Y a≠0)(D:Y 0≠Y 1∧Y 2≠Y 3)(M:BalancedMonomialOnly Y):
    CrossProductsDistinct Y:=by
  have C:=balanced_monomial_cross_products_ne ny M
  intro a b c d E
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [Bool.false_eq_true, eq_self, ite_false, ite_true] at E
  all_goals first
    | exact ⟨rfl,rfl⟩
    | exact False.elim (D.1 (mul_right_cancel₀ (ny _) E))
    | exact False.elim (D.1 (mul_right_cancel₀ (ny _) E.symm))
    | exact False.elim (D.2 (mul_left_cancel₀ (ny _) E))
    | exact False.elim (D.2 (mul_left_cancel₀ (ny _) E.symm))
    | exact False.elim (C.1 E)
    | exact False.elim (C.1 E.symm)
    | exact False.elim (C.2 E)
    | exact False.elim (C.2 E.symm)

theorem generic_principal_mixed_products_distinct {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ):
    CrossProductsDistinct (phaseFugacity θ):=
  mixed_products_distinct_of_rigidity (phaseFugacity_nonzero θ)
    (generic_principal_doublets_distinct P A) (generic_principal_balanced_monomial_only P A)

theorem edgeNum_zero_as_bool {Y:Flavors}{x y:ℂ}(E:edgeNum Y x y=0):
    ∃b:Bool,x=Y (if b then 3 else 2)*y:=by
  rcases mul_eq_zero.mp E with H|H
  · exact ⟨false,sub_eq_zero.mp H⟩
  · exact ⟨true,sub_eq_zero.mp H⟩

theorem edgeDen_zero_as_bool {Y:Flavors}{x y:ℂ}(E:edgeDen Y x y=0):
    ∃b:Bool,y=Y (if b then 1 else 0)*x:=by
  rcases mul_eq_zero.mp E with H|H
  · exact ⟨false,(sub_eq_zero.mp H).symm⟩
  · exact ⟨true,(sub_eq_zero.mp H).symm⟩

theorem fixed_lower_pair_oriented_upper_unique {Y:Flavors}(D:CrossProductsDistinct Y)
    {x y u v:ℂ}(ny:y≠0)
    (N:edgeNum Y x u=0)(P:edgeDen Y y u=0)
    (N':edgeNum Y x v=0)(P':edgeDen Y y v=0):u=v:=by
  obtain ⟨b,B⟩:=edgeNum_zero_as_bool N
  obtain ⟨a,A⟩:=edgeDen_zero_as_bool P
  obtain ⟨d,F⟩:=edgeNum_zero_as_bool N'
  obtain ⟨c,C⟩:=edgeDen_zero_as_bool P'
  have E:Y (if a then 1 else 0)*Y (if b then 3 else 2)=
      Y (if c then 1 else 0)*Y (if d then 3 else 2):=by
    apply mul_right_cancel₀ ny
    calc
      _=Y (if b then 3 else 2)*u:=by rw [A];ring
      _=x:=B.symm
      _=Y (if d then 3 else 2)*v:=F
      _=_:=by rw [C];ring
  obtain ⟨rfl,_⟩:=D a b c d E
  exact A.trans C.symm

theorem fixed_upper_pair_oriented_lower_unique {Y:Flavors}(D:CrossProductsDistinct Y)
    (H:∀a,Y a≠0){x y u v:ℂ}(nu:u≠0)
    (N:edgeNum Y x u=0)(P:edgeDen Y x v=0)
    (N':edgeNum Y y u=0)(P':edgeDen Y y v=0):x=y:=by
  obtain ⟨b,B⟩:=edgeNum_zero_as_bool N
  obtain ⟨a,A⟩:=edgeDen_zero_as_bool P
  obtain ⟨d,F⟩:=edgeNum_zero_as_bool N'
  obtain ⟨c,C⟩:=edgeDen_zero_as_bool P'
  have E:Y (if a then 1 else 0)*Y (if b then 3 else 2)=
      Y (if c then 1 else 0)*Y (if d then 3 else 2):=by
    apply mul_right_cancel₀ nu
    calc
      _=Y (if a then 1 else 0)*x:=by rw [B,mul_assoc]
      _=v:=A.symm
      _=Y (if c then 1 else 0)*y:=C
      _=_:=by rw [F,mul_assoc]
  obtain ⟨_,rfl⟩:=D a b c d E
  exact B.trans F.symm

#print axioms generic_principal_mixed_products_distinct
#print axioms fixed_lower_pair_oriented_upper_unique
#print axioms fixed_upper_pair_oriented_lower_unique
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
