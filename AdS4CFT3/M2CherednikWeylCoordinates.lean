import AdS4CFT3.M2CherednikNormalContacts
/-! # Left and right Weyl actions in physical PBW coordinates
Right multiplication relabels only the terminal permutation. Left
multiplication simultaneously renames the coefficient polynomial and
its momenta. Neither operation induces hidden lower-order contacts. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open MvPolynomial
open M2DunklFinite (relabel)
variable {N:ℕ}

def momentumPerm (g:Group N):Exponent N≃Exponent N:=Finsupp.equivCongrLeft g

theorem transport_is_rename (g:Group N)(b:Exponent N):transported g b=momentumPerm g b:=by
  change Multiset.toFinsupp (↑((colorList b).map g))=Finsupp.equivMapDomain g b
  rw [Finsupp.equivMapDomain_eq_mapDomain,Multiset.toFinsupp_eq_iff,←Finsupp.toMultiset_map]
  change Multiset.map g (↑(colorList b))=_
  rw [colorList,Multiset.coe_toList]

def rightLabel (g:Group N):Label N≃Label N:=(Equiv.mulRight g).prodCongr (Equiv.refl _)
def leftLabel (g:Group N):Label N≃Label N:=(Equiv.mulLeft g).prodCongr (momentumPerm g)
def rightCoeffs (g:Group N)(A:Coefficients N):Coefficients N:=Finsupp.equivMapDomain (rightLabel g) A
def leftCoeffs (g:Group N)(A:Coefficients N):Coefficients N:=
  Finsupp.mapRange (relabel g) (map_zero _) (Finsupp.equivMapDomain (leftLabel g) A)

theorem push_right_value (g:Group N)(A:Coefficients N)(h:Group N)(b:Exponent N):
    rightCoeffs g A (h*g,b)=A (h,b):=by
  change Finsupp.equivMapDomain (rightLabel g) A (rightLabel g (h,b))=_
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]

theorem push_left_value (g:Group N)(A:Coefficients N)(h:Group N)(b:Exponent N):
    leftCoeffs g A (g*h,transported g b)=relabel g (A (h,b)):=by
  rw [transport_is_rename]
  change relabel g (Finsupp.equivMapDomain (leftLabel g) A (leftLabel g (h,b)))=_
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]

theorem right_push_single (g:Group N)(u:Label N)(f:State N):
    rightCoeffs g (Finsupp.single u f)=Finsupp.single (u.1*g,u.2) f:=
  Finsupp.equivMapDomain_single _ _ _

theorem left_push_single (g:Group N)(u:Label N)(f:State N):
    leftCoeffs g (Finsupp.single u f)=Finsupp.single (g*u.1,transported g u.2) (relabel g f):=by
  rw [leftCoeffs,Finsupp.equivMapDomain_single,Finsupp.mapRange_single,transport_is_rename];rfl

theorem right_push_add (g:Group N)(A B:Coefficients N):
    rightCoeffs g (A+B)=rightCoeffs g A+rightCoeffs g B:=by
  apply Finsupp.ext;intro u;rfl

theorem left_push_add (g:Group N)(A B:Coefficients N):
    leftCoeffs g (A+B)=leftCoeffs g A+leftCoeffs g B:=by
  apply Finsupp.ext;intro u;exact map_add (relabel g) _ _

theorem right_weyl_coordinates (c:ℂ)(g:Group N)(A:Coefficients N):
    normalAction N c A*permOp g=normalAction N c (rightCoeffs g A):=by
  induction A using Finsupp.induction_linear with
  | zero=>simp [rightCoeffs]
  | add A B hA hB=>rw [map_add,add_mul,hA,hB,right_push_add,map_add]
  | single u f=>rw [right_push_single,one_label,one_label,right_permutation_entry]

theorem left_weyl_coordinates (c:ℂ)(g:Group N)(A:Coefficients N):
    permOp g*normalAction N c A=normalAction N c (leftCoeffs g A):=by
  induction A using Finsupp.induction_linear with
  | zero=>simp [leftCoeffs]
  | add A B hA hB=>rw [map_add,mul_add,hA,hB,left_push_add,map_add]
  | single u f=>rw [left_push_single,one_label,one_label,left_permutation_entry]

#print axioms right_weyl_coordinates
#print axioms left_weyl_coordinates
end AdS4CFT3.M2CherednikPBW
