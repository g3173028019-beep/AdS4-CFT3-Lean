import AdS4CFT3.TwistedABJMRankThreeLevelOneSecondaryPolynomial
import AdS4CFT3.TwistedABJMRankThreeSquareClearedEquations
/-! # Universal polynomial pair in both the ratio and the chemical parameters
At k=τ=1, r=(Y₀Y₁)⁻¹. Clear also the regular parameter-only
denominators of the second canceled polynomial using the true
homogeneous exterior mutual link and the nonzero flavor K
denominator. The resulting second scalar equation is jointly
polynomial in all four chemical fugacities and z. It differs
from the preceding canceled physical equation by exactly the
nonzero factor Y₀Y₂ (Y₀−Y₁) times the actual exterior matter
denominator. This creates an actual continuous joint polynomial
pair suitable for compact common-root exclusion. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

def levelOneSquareCN0(Y:Flavors)(z:ℂ):ℂ:=
  Y 0*Y 1*(z-Y 2*Y 3)*(z-(Y 3)^2)
def levelOneSquareBN0(Y:Flavors)(z:ℂ):ℂ:=
  (1-Y 0*(Y 2)^2*z)*(Y 1-z)
def levelOneSquareExteriorMutualNum(Y:Flavors):ℂ:=squareHomNum Y (Y 0*Y 1) 1
def levelOneSquareExteriorMutualDen(Y:Flavors):ℂ:=edgeDen Y (Y 0*Y 1) 1
def levelOneSquareJointSecondary(Y:Flavors)(z:ℂ):ℂ:=
  z*(Y 0*Y 2)*levelOneSquareExteriorMutualNum Y*Y 0*Y 1*(1-Y 3*z)*
    (Y 0*levelOneSquareCN0 Y z*levelOneSquareBD Y z-levelOneSquareBN0 Y z*levelOneSquareCD Y z)*
    (Y 0-Y 1)-
    (Y 0*Y 1*(Y 2-Y 3))*levelOneSquareExteriorMutualDen Y*(Y 1-Y 0*Y 2*z)*
      (Y 0*Y 2*levelOneSquareAN Y z*levelOneSquareCD Y z-
        Y 0*levelOneSquareCN0 Y z*levelOneSquareAD Y z)

theorem level_one_mutual_den_nonzero {Y:Flavors}(ny:∀a,Y a≠0)
    (R:regular Y ((Y 0*Y 1)⁻¹)):
    levelOneSquareExteriorMutualDen Y≠0:=by
  have H:regularEdge Y (Y 0*Y 1) 1:=regular_homogeneous_edge
    (mul_ne_zero (ny 0) (ny 1)) (by simpa only [one_div] using R)
  exact H.2

theorem level_one_joint_secondary_identity {Y:Flavors}(ny:∀a,Y a≠0)
    (D:Y 0≠Y 1)(R:regular Y ((Y 0*Y 1)⁻¹))(z:ℂ):
    levelOneSquareJointSecondary Y z=
      (Y 0*Y 2)*(Y 0-Y 1)*levelOneSquareExteriorMutualDen Y*
        levelOneSquareSecondaryPolynomial Y z ((Y 0*Y 1)⁻¹):=by
  have nr:levelOneSquareExteriorMutualDen Y≠0:=level_one_mutual_den_nonzero ny R
  have M:matter Y ((Y 0*Y 1)⁻¹)=levelOneSquareExteriorMutualNum Y/levelOneSquareExteriorMutualDen Y:=by
    simpa only [one_div,levelOneSquareExteriorMutualNum,levelOneSquareExteriorMutualDen] using
      (squareHomNum_div Y (x:=Y 0*Y 1) (y:=1) (mul_ne_zero (ny 0) (ny 1))).symm
  unfold levelOneSquareSecondaryPolynomial
  rw [M]
  unfold levelOneSquareJointSecondary levelOneSquareCN0 levelOneSquareBN0
    levelOneSquareAN levelOneSquareCN levelOneSquareBN squareFlavorK
  field_simp [ny 0,ny 2,sub_ne_zero.mpr D,nr]
  <;>ring

theorem level_one_actual_joint_secondary_zero
    {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y)(D:Y 0≠Y 1)
    {z r:ℂ}(H:rankThreeAdmissibleRatios Y z r)(T:1^3*(Y 0*Y 1)^1*r^1=1)
    (Q:rankThreeReducedScale 1 1 Y z r*
      (rankThreeReducedC 1 1 Y z r-rankThreeReducedB 1 Y z)=
      squareFlavorK Y*rankThreeReducedB 1 Y z*(rankThreeReducedA Y z-rankThreeReducedC 1 1 Y z r)):
    levelOneSquareJointSecondary Y z=0:=by
  have E:=level_one_exterior_ratio_inverse ny T
  subst r
  rw [level_one_joint_secondary_identity ny D H.2.2.2.2.2.2,
    level_one_actual_secondary_polynomial_zero ny Bal H T Q,mul_zero]

theorem level_one_joint_quartic_continuous:Continuous (fun p : Flavors × ℂ =>levelOneSquareQuartic p.1 p.2):=by
  unfold levelOneSquareQuartic
  fun_prop

theorem level_one_joint_secondary_continuous:Continuous (fun p : Flavors × ℂ =>levelOneSquareJointSecondary p.1 p.2):=by
  unfold levelOneSquareJointSecondary levelOneSquareExteriorMutualNum levelOneSquareExteriorMutualDen
    squareHomNum edgeNum edgeDen levelOneSquareAN levelOneSquareAD levelOneSquareBN0
    levelOneSquareBD levelOneSquareCN0 levelOneSquareCD
  fun_prop

#print axioms level_one_actual_joint_secondary_zero
#print axioms level_one_joint_secondary_continuous
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
