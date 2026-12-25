import AdS4CFT3.TwistedABJMRankThreeActualChiralSquare
import AdS4CFT3.TwistedABJMPhysicalDoubletOrientation
/-! # Every actual four-flavor directed square admits the physical chart ordering
The actual numerator labels are 2,3 in either order and the
denominator labels are 0,1 in either order. Independently
exchanging the two labels within each chirality doublet makes
the actual square value relations exactly the fixed order of
the normalized closed-square chart. The original physical
equations are unchanged under this reorientation. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem lower_flavor_pair_order {b d:Fin 4}(B:b.val<2)(D:d.val<2)(ne:b≠d):
    b=0∧d=1∨b=1∧d=0:=by
  have T:b.val≠d.val:=fun h=>ne (Fin.ext h)
  have E:(b.val=0∧d.val=1)∨(b.val=1∧d.val=0):=by omega
  rcases E with ⟨h,j⟩|⟨h,j⟩
  · exact Or.inl ⟨Fin.ext h,Fin.ext j⟩
  · exact Or.inr ⟨Fin.ext h,Fin.ext j⟩

theorem upper_flavor_pair_order {a c:Fin 4}(A:2≤a.val)(C:2≤c.val)(ne:a≠c):
    a=2∧c=3∨a=3∧c=2:=by
  have T:a.val≠c.val:=fun h=>ne (Fin.ext h)
  have E:(a.val=2∧c.val=3)∨(a.val=3∧c.val=2):=by
    have h:=a.isLt;have j:=c.isLt;omega
  rcases E with ⟨h,j⟩|⟨h,j⟩
  · exact Or.inl ⟨Fin.ext h,Fin.ext j⟩
  · exact Or.inr ⟨Fin.ext h,Fin.ext j⟩

theorem ActualFourFlavorSquare.orient_flavors {Y:Flavors}{ξ η:Fin 3→ℂ}(Q:ActualFourFlavorSquare Y ξ η):
    ∃l u:Bool,orientDoublets Y l u 0=Y Q.b∧orientDoublets Y l u 1=Y Q.d∧
      orientDoublets Y l u 2=Y Q.a∧orientDoublets Y l u 3=Y Q.c:=by
  obtain ⟨b,d⟩|⟨b,d⟩:=lower_flavor_pair_order Q.bDenominator Q.dDenominator Q.denominatorDistinct <;>
    obtain ⟨a,c⟩|⟨a,c⟩:=upper_flavor_pair_order Q.aNumerator Q.cNumerator Q.numeratorDistinct
  · exact ⟨false,false,by simp [orientDoublets,b,d,a,c]⟩
  · exact ⟨false,true,by simp [orientDoublets,b,d,a,c]⟩
  · exact ⟨true,false,by simp [orientDoublets,b,d,a,c]⟩
  · exact ⟨true,true,by simp [orientDoublets,b,d,a,c]⟩

theorem ActualFourFlavorSquare.orient_ratio_values {Y:Flavors}{ξ η:Fin 3→ℂ}
    (Q:ActualFourFlavorSquare Y ξ η)(ny:∀a,Y a≠0)(nx:∀i,ξ i≠0):
    ∃l u:Bool,
      η Q.L.u/ξ Q.L.x=(orientDoublets Y l u 2)⁻¹∧
      η Q.L.v/ξ Q.L.y=(orientDoublets Y l u 3)⁻¹∧
      η Q.L.u/ξ Q.L.y=orientDoublets Y l u 0∧
      η Q.L.v/ξ Q.L.x=orientDoublets Y l u 1:=by
  obtain ⟨l,u,A,B,C,D⟩:=Q.orient_flavors
  refine ⟨l,u,?_⟩
  rw [A,B,C,D]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Q.valueA]
    field_simp [nx Q.L.x]
  · rw [Q.valueC]
    field_simp [nx Q.L.y]
  · apply (div_eq_iff (nx Q.L.y)).mpr
    rw [Q.valueB];field_simp [ny Q.b]
  · apply (div_eq_iff (nx Q.L.x)).mpr
    rw [Q.valueD];field_simp [ny Q.d]

#print axioms ActualFourFlavorSquare.orient_ratio_values
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
