import AdS4CFT3.TwistedABJMGenericPrincipalMonomialRigidity
import AdS4CFT3.TwistedABJMClosedSquareActualRows
/-! # An extra vertex attached only to an alternating square must coincide
At a four-flavor square with distinct normalized doublet labels,
an extra lower vertex that has a numerator and denominator link
to the two opposite square vertices must either coincide with
one of the original square lower roots or force the forbidden
cross-product relation Y₀Y₃=Y₁Y₂. The analogous extra upper
vertex forces Y₀Y₂=Y₁Y₃ or coincides with an existing upper root.
At generic principal fugacities those cross relations are
excluded by exact monomial independence. This is an algebraic
obstruction to noncoincident five-vertex chiral components,
not yet a classification of arbitrary six-vertex overlaps. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

structure SquareValuePattern(Y:Flavors)(x y u v:ℂ):Prop where
  zeroA:x=Y 2*u
  zeroB:y=Y 3*v
  poleC:u=Y 0*y
  poleD:v=Y 1*x

theorem attached_lower_only_square_duplicate {Y:Flavors}{x y u v e:ℂ}
    (ny:∀a,Y a≠0)(nu:u≠0)(nv:v≠0)(M:BalancedMonomialOnly Y)
    (Q:SquareValuePattern Y x y u v)
    (R:(edgeNum Y e u=0∧edgeDen Y e v=0)∨(edgeNum Y e v=0∧edgeDen Y e u=0)):
    e=x∨e=y:=by
  by_contra! ne
  have cross: Y 0*Y 3≠Y 1*Y 2:=(balanced_monomial_cross_products_ne ny M).1
  rcases R with ⟨A,B⟩|⟨A,B⟩
  · have E:e=Y 3*u:=sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_left
      (fun T=>ne.1 ((sub_eq_zero.mp T).trans Q.zeroA.symm)))
    have F:Y 0*e=v:=sub_eq_zero.mp ((mul_eq_zero.mp B).resolve_right
      (fun T=>ne.1 (mul_left_cancel₀ (ny 1) ((sub_eq_zero.mp T).trans Q.poleD))))
    apply cross
    apply mul_right_cancel₀ nu
    calc
      _=Y 0*e:=by rw [E,mul_assoc]
      _=v:=F
      _=Y 1*x:=Q.poleD
      _=_:=by rw [Q.zeroA,mul_assoc]
  · have E:e=Y 2*v:=sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_right
      (fun T=>ne.2 ((sub_eq_zero.mp T).trans Q.zeroB.symm)))
    have F:Y 1*e=u:=sub_eq_zero.mp ((mul_eq_zero.mp B).resolve_left
      (fun T=>ne.2 (mul_left_cancel₀ (ny 0) ((sub_eq_zero.mp T).trans Q.poleC))))
    apply cross
    apply mul_right_cancel₀ nv
    calc
      _=Y 0*y:=by rw [Q.zeroB,mul_assoc]
      _=u:=Q.poleC.symm
      _=Y 1*e:=F.symm
      _=_:=by rw [E,mul_assoc]

theorem attached_upper_only_square_duplicate {Y:Flavors}{x y u v f:ℂ}
    (ny:∀a,Y a≠0)(nx:x≠0)(nz:y≠0)(M:BalancedMonomialOnly Y)
    (Q:SquareValuePattern Y x y u v)
    (R:(edgeNum Y x f=0∧edgeDen Y y f=0)∨(edgeNum Y y f=0∧edgeDen Y x f=0)):
    f=u∨f=v:=by
  by_contra! ne
  have cross:Y 0*Y 2≠Y 1*Y 3:=(balanced_monomial_cross_products_ne ny M).2
  rcases R with ⟨A,B⟩|⟨A,B⟩
  · have E:x=Y 3*f:=sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_left
      (fun T=>ne.1 (mul_left_cancel₀ (ny 2) ((sub_eq_zero.mp T).symm.trans Q.zeroA))))
    have F:Y 1*y=f:=sub_eq_zero.mp ((mul_eq_zero.mp B).resolve_left
      (fun T=>ne.1 ((sub_eq_zero.mp T).symm.trans Q.poleC.symm)))
    apply cross
    apply mul_right_cancel₀ nz
    calc
      _=Y 2*u:=by rw [Q.poleC];ring
      _=x:=Q.zeroA.symm
      _=Y 3*f:=E
      _=_:=by rw [←F];ring
  · have E:y=Y 2*f:=sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_right
      (fun T=>ne.2 (mul_left_cancel₀ (ny 3) ((sub_eq_zero.mp T).symm.trans Q.zeroB))))
    have F:Y 0*x=f:=sub_eq_zero.mp ((mul_eq_zero.mp B).resolve_right
      (fun T=>ne.2 ((sub_eq_zero.mp T).symm.trans Q.poleD.symm)))
    apply cross
    apply mul_right_cancel₀ nx
    calc
      _=Y 2*f:=by rw [←F];ring
      _=y:=E.symm
      _=Y 3*v:=Q.zeroB
      _=_:=by rw [Q.poleD];ring

#print axioms attached_lower_only_square_duplicate
#print axioms attached_upper_only_square_duplicate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
