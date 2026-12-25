import AdS4CFT3.TwistedABJMPrincipalGeneralNonzeroLimit
import AdS4CFT3.TwistedABJMGenusOneActiveIndex
/-! # Strict physical coefficient boundary exclusion
The all-genus local spectrum condition excludes both types of
obstructions on the matter-regular quotient zero set: repeated
root realizations and a vanishing coefficient Jacobian. Under
this condition every extracted finite matter-regular quotient
limit, regardless of orbital weight, is an actual active orbit.
In contrast, the weaker positive-genus condition needed only
to exclude repeated roots with nonzero determinant. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Matrix
variable {N:ℕ}

def strictPhysicalBoundaryExcludedAtRank(N k:ℕ)(τ:ℂ)(Y:Flavors):Prop:=
  ∀z:CoeffPoint N,configurationRegular Y (lowerTuple z) (upperTuple z)→
    quotientRows k τ Y (coefficientMap z)=0→
    Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z)∧
      (quotientJacobian k τ Y (coefficientMap z)).det≠0

theorem general_strict_boundary_implies_pureWeyl_exclusion {k:ℕ}{τ:ℂ}{Y:Flavors}
    (H:strictPhysicalBoundaryExcludedAtRank N k τ Y):pureWeylBoundaryExcludedAtRank N k τ Y:=
  fun z R Q _=>⟨(H z R Q).1,(H z R Q).2.1⟩

theorem general_strict_boundary_limit_is_actual {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)
    (H:strictPhysicalBoundaryExcludedAtRank N k τ Y)(z:CoeffPoint N)
    (nx:∀i,lowerTuple z i≠0)(nz:∀j,upperTuple z j≠0)
    (R:∀i j,regularEdge Y (lowerTuple z i) (upperTuple z j))
    (Q:quotientRows k τ Y (coefficientMap z)=0):
    ActiveOriginalVacuum k τ Y z:=by
  have C:configurationRegular Y (lowerTuple z) (upperTuple z):=
    ⟨nx,nz,fun i j=>homogeneous_edge_implies_ratio_regular (nx i) (R i j)⟩
  obtain ⟨X,Z,D⟩:=H z C Q
  have V:OriginalRegularVacuum k τ Y z:=
    ⟨X,Z,C,zero_quotient_recovers_original ny B z C Q⟩
  exact ⟨V,(actual_handle_nonzero_iff_quotient_det ny B V).mpr D⟩

#print axioms general_strict_boundary_limit_is_actual
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
