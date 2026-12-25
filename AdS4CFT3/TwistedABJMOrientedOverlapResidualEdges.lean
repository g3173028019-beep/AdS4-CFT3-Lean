import AdS4CFT3.TwistedABJMGenericMonomialGapRegularity
import AdS4CFT3.TwistedABJMSquareAttachedVertexDegeneracy
import AdS4CFT3.TwistedABJMRankThreeOverlappingSquares
/-! # Exact geometry of the two residual edges of an oriented overlapping square
For an original oriented four-flavor square, suppose a second
square shares its first zero edge (or its first pole edge),
with the remaining lower and upper roots Weyl-distinct.
The complementary exterior links then force the alternate
flavor assignment, fixing the two unaccounted relative
holonomies as explicit chemical monomials. Each has an
exponent gap ≥2, so their genuine physical matter factors
are regular in a generic balanced chemical chamber.
In this orientation the overlapping graph thus has exactly
seven singular links and two regular residual links; the
singular rate consistency and handle asymptotics of that
graph are separate unresolved tasks. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex

theorem overlap_residual_ratios_regular {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(M:BalancedMonomialOnly Y):
    regular Y ((Y 0)^2*Y 2)∧regular Y ((Y 1)^2*Y 2)∧
      regular Y ((Y 0*(Y 2)^2)⁻¹)∧regular Y (Y 1*Y 2/Y 3):=by
  obtain ⟨H₁,H₂,H₃,H₄⟩:=overlapping_square_cross_monomials_regular ny B M
  have E₁:physicalFlavorMonomial Y ![2,0,1,0]=(Y 0)^2*Y 2:=by
    simp [physicalFlavorMonomial,Fin.prod_univ_four]
  have E₂:physicalFlavorMonomial Y ![0,2,1,0]=(Y 1)^2*Y 2:=by
    simp [physicalFlavorMonomial,Fin.prod_univ_four]
  have E₃:physicalFlavorMonomial Y ![-1,0,-2,0]=(Y 0*(Y 2)^2)⁻¹:=by
    simp [physicalFlavorMonomial,Fin.prod_univ_four,zpow_neg,mul_inv_rev,mul_comm]
  have E₄:physicalFlavorMonomial Y ![0,1,1,-1]=Y 1*Y 2/Y 3:=by
    simp [physicalFlavorMonomial,Fin.prod_univ_four,zpow_neg,div_eq_mul_inv]
  rw [E₁] at H₁;rw [E₂] at H₂;rw [E₃] at H₃;rw [E₄] at H₄
  exact ⟨H₁,H₂,H₃,H₄⟩

theorem overlap_common_zero_residual_edges_regular {Y:Flavors}{x y u v e f:ℂ}
    (ny:∀a,Y a≠0)(B:balanced Y)(M:BalancedMonomialOnly Y)
    (nx:x≠0)(nz:y≠0)(ne:e≠0)
    (P:SquareValuePattern Y x y u v)(ey:e≠y)(fv:f≠v)
    (UE:edgeDen Y e u=0)(XF:edgeDen Y x f=0):
    e=u/(Y 1)∧f=Y 0*x∧f/y=(Y 0)^2*Y 2∧v/e=(Y 1)^2*Y 2∧
      regularEdge Y y f∧regularEdge Y e v:=by
  have A:Y 1*e=u:=sub_eq_zero.mp ((mul_eq_zero.mp UE).resolve_left
    (fun h=>ey (mul_left_cancel₀ (ny 0) ((sub_eq_zero.mp h).trans P.poleC))))
  have C:Y 0*x=f:=sub_eq_zero.mp ((mul_eq_zero.mp XF).resolve_right
    (fun h=>fv ((sub_eq_zero.mp h).symm.trans P.poleD.symm)))
  have er:e=u/Y 1:=(eq_div_iff (ny 1)).mpr (by rw [mul_comm,A])
  have fx:f=Y 0*x:=C.symm
  have RF:f/y=(Y 0)^2*Y 2:=by
    rw [fx,P.zeroA,P.poleC]
    field_simp [nz] <;>ring
  have RV:v/e=(Y 1)^2*Y 2:=by
    rw [P.poleD,P.zeroA,←A]
    field_simp [ne] <;>ring
  obtain ⟨R1,R2,_,_⟩:=overlap_residual_ratios_regular ny B M
  exact ⟨er,fx,RF,RV,regular_homogeneous_edge nz (RF.symm ▸ R1),
    regular_homogeneous_edge ne (RV.symm ▸ R2)⟩

theorem overlap_common_pole_residual_edges_regular {Y:Flavors}{x y u v e f:ℂ}
    (ny:∀a,Y a≠0)(B:balanced Y)(M:BalancedMonomialOnly Y)
    (nx:x≠0)(nz:y≠0)(ne:e≠0)(nf:f≠0)(nu:u≠0)
    (P:SquareValuePattern Y x y u v)(ex:e≠x)(fv:f≠v)
    (EU:edgeNum Y e u=0)(YF:edgeNum Y y f=0):
    e=Y 3*u∧y=Y 2*f∧f/x=(Y 0*(Y 2)^2)⁻¹∧v/e=Y 1*Y 2/Y 3∧
      regularEdge Y x f∧regularEdge Y e v:=by
  have E:e=Y 3*u:=sub_eq_zero.mp ((mul_eq_zero.mp EU).resolve_left
    (fun h=>ex ((sub_eq_zero.mp h).trans P.zeroA.symm)))
  have F:y=Y 2*f:=sub_eq_zero.mp ((mul_eq_zero.mp YF).resolve_right
    (fun h=>fv (mul_left_cancel₀ (ny 3) ((sub_eq_zero.mp h).symm.trans P.zeroB))))
  have RF:f/x=(Y 0*(Y 2)^2)⁻¹:=by
    rw [P.zeroA,P.poleC,F]
    field_simp [nf,ny 0,ny 2] <;>ring
  have RV:v/e=Y 1*Y 2/Y 3:=by
    rw [P.poleD,P.zeroA,E]
    field_simp [nu,ny 3] <;>ring
  obtain ⟨_,_,R1,R2⟩:=overlap_residual_ratios_regular ny B M
  exact ⟨E,F,RF,RV,regular_homogeneous_edge nx (RF.symm ▸ R1),
    regular_homogeneous_edge ne (RV.symm ▸ R2)⟩

#print axioms overlap_common_zero_residual_edges_regular
#print axioms overlap_common_pole_residual_edges_regular
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
