import AdS4CFT3.TwistedABJMFiniteChiralRepeatedRowSlope
import AdS4CFT3.TwistedABJMClosedSquareFlavorSimplification
/-! # Exact two-link factor of a simple chiral repeated-root derivative

A repeated lower root with one zero of flavor 2 and one pole
of flavor 1 has one common linear factor in the cleared
numerator and denominator. Cancelling them gives precisely
the same two-link normalized residue −K appearing in the
physical four-flavor square. A repeated upper root with the
same two flavor orientations has the identical coefficient.
These are exact local derivative coefficients, independent
of any exterior matter or assumed defect-rate relation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

def lowerPairNumerator(Y:Flavors)(z u v:ℂ):ℂ:=
  (Y 0*Y 1)^2*(z-Y 3*u)*edgeNum Y z v
def lowerPairDenominator(Y:Flavors)(z u v:ℂ):ℂ:=
  Y 1*(Y 0*z-v)*edgeDen Y z u

def upperPairNumerator(Y:Flavors)(z u v:ℂ):ℂ:=
  (Y 0*Y 1)^2*Y 2*(u-Y 3*z)*edgeNum Y v z
def upperPairDenominator(Y:Flavors)(z u v:ℂ):ℂ:=
  (Y 0*v-z)*edgeDen Y u z

theorem upper_simple_pair_coefficient
    {Y:Flavors}(R:SquareFlavorRegular Y){z u v:ℂ}(nz:z≠0)
    (U:u=Y 2*z)(V:Y 1*v=z):
    upperPairDenominator Y z u v≠0∧
      upperPairNumerator Y z u v=(-squareFlavorK Y)*upperPairDenominator Y z u v:=by
  let a:=Y 0;let b:=Y 1;let c:=Y 2;let d:=Y 3
  have na:a≠0:=R.ny 0
  have nb:b≠0:=R.ny 1
  have nc:c≠0:=R.ny 2
  have E:v=z*b⁻¹:=by apply mul_left_cancel₀ nb;rw [V,mul_comm b,mul_assoc,inv_mul_cancel₀ nb,mul_one]
  have ac:a*c-1≠0:=sub_ne_zero.mpr R.cross02
  have bc:b*c-1≠0:=sub_ne_zero.mpr R.cross12
  have ab:a-b≠0:=sub_ne_zero.mpr R.lowerPair
  have A:a*b⁻¹-1=(a-b)/b:=by field_simp [nb]
  constructor
  · unfold upperPairDenominator edgeDen
    rw [E,U]
    change (a*(z*b⁻¹)-z)*((a*(c*z)-z)*(b*(c*z)-z))≠0
    rw [show a*(z*b⁻¹)-z=(a*b⁻¹-1)*z by ring,
      show a*(c*z)-z=(a*c-1)*z by ring,show b*(c*z)-z=(b*c-1)*z by ring,A]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero ab nb) nz)
      (mul_ne_zero (mul_ne_zero ac nz) (mul_ne_zero bc nz))
  · rw [←(squareFlavorRegular_residue_products R).1]
    unfold upperPairNumerator upperPairDenominator edgeNum edgeDen squareResidueA squareResidueD letterDefect
    rw [U,E]
    change (a*b)^2*c*(c*z-d*z)*((z*b⁻¹-c*z)*(z*b⁻¹-d*z))=
      ((1-d*c⁻¹)/((1-c⁻¹/a)*(1-c⁻¹/b))*((1-c*b)*(1-d*b)/(1-b/a)))*
        ((a*(z*b⁻¹)-z)*((a*(c*z)-z)*(b*(c*z)-z)))
    have X:1-c⁻¹/a=(a*c-1)/(a*c):=by field_simp [na,nc]
    have W:1-c⁻¹/b=(b*c-1)/(b*c):=by field_simp [nb,nc]
    have T:1-b/a=(a-b)/a:=by field_simp [na]
    rw [X,W,T]
    field_simp [na,nb,nc,ac,bc,ab] <;>ring

theorem lower_simple_pair_coefficient
    {Y:Flavors}(R:SquareFlavorRegular Y){z u v:ℂ}(nz:z≠0)
    (U:z=Y 2*u)(V:Y 1*z=v):
    lowerPairDenominator Y z u v≠0∧
      lowerPairNumerator Y z u v=(-squareFlavorK Y)*lowerPairDenominator Y z u v:=by
  let a:=Y 0;let b:=Y 1;let c:=Y 2;let d:=Y 3
  have nc:c≠0:=R.ny 2
  have nb:b≠0:=R.ny 1
  have na:a≠0:=R.ny 0
  have E:u=z*c⁻¹:=by apply mul_left_cancel₀ nc; rw [←U,mul_comm c,mul_assoc,inv_mul_cancel₀ nc,mul_one]
  have F:v=b*z:=V.symm
  have ac:a-c⁻¹≠0:=by
    intro H;apply R.cross02
    have H':a=c⁻¹:=sub_eq_zero.mp H
    change a*c=1;rw [H',inv_mul_cancel₀ nc]
  have bc:b-c⁻¹≠0:=by
    intro H;apply R.cross12
    have H':b=c⁻¹:=sub_eq_zero.mp H
    change b*c=1;rw [H',inv_mul_cancel₀ nc]
  have az:a-b≠0:=sub_ne_zero.mpr R.lowerPair
  constructor
  · unfold lowerPairDenominator edgeDen
    rw [E,F]
    change b*(a*z-b*z)*((a*z-z*c⁻¹)*(b*z-z*c⁻¹))≠0
    rw [show a*z-b*z=(a-b)*z by ring,show a*z-z*c⁻¹=(a-c⁻¹)*z by ring,
      show b*z-z*c⁻¹=(b-c⁻¹)*z by ring]
    exact mul_ne_zero (mul_ne_zero nb (mul_ne_zero az nz))
      (mul_ne_zero (mul_ne_zero ac nz) (mul_ne_zero bc nz))
  · have T: Y 1*(z*(Y 1)⁻¹)=z:=by rw [mul_comm (Y 1),mul_assoc,inv_mul_cancel₀ (R.ny 1),mul_one]
    have G:=(upper_simple_pair_coefficient R nz (u:=Y 2*z) (v:=z*(Y 1)⁻¹) rfl T).2
    have PN:lowerPairNumerator Y z u v=(b^2/c^2)*upperPairNumerator Y z (Y 2*z) (z*(Y 1)⁻¹):=by
      unfold lowerPairNumerator upperPairNumerator edgeNum
      rw [E,F]
      change (a*b)^2*(z-d*(z*c⁻¹))*((z-c*(b*z))*(z-d*(b*z)))=
        (b^2/c^2)*((a*b)^2*c*(c*z-d*z)*((z*b⁻¹-c*z)*(z*b⁻¹-d*z)))
      field_simp [nb,nc] <;>ring
    have PD:lowerPairDenominator Y z u v=(b^2/c^2)*upperPairDenominator Y z (Y 2*z) (z*(Y 1)⁻¹):=by
      unfold lowerPairDenominator upperPairDenominator edgeDen
      rw [E,F]
      change b*(a*z-b*z)*((a*z-z*c⁻¹)*(b*z-z*c⁻¹))=
        (b^2/c^2)*((a*(z*b⁻¹)-z)*((a*(c*z)-z)*(b*(c*z)-z)))
      field_simp [nb,nc] <;>ring
    rw [PN,PD,G]
    ring

#print axioms lower_simple_pair_coefficient
#print axioms upper_simple_pair_coefficient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
