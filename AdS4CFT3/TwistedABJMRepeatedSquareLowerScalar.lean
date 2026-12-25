import AdS4CFT3.TwistedABJMClosedSquareFlavorSimplification
/-! # Reduced first-derivative constraint for a duplicated lower square root
Suppose the actual repeated lower root z has the flavor-2 zero
edge u=z/Y₂ and flavor-1 pole edge v=Y₁ z, with a remaining
regular edge of ratio t. The algebraic first-derivative equation
of the full true lower polynomial, after cancellation of z⁵,
is equivalent to z^k(-K)M(t)=1. In contrast to the isolated
simple-square equations, a repeated root fixes the normalized
coefficient itself, not only a ratio with another vanishing
defect. This is a necessary physical constraint of the five-active
rank-three boundary, with all remaining letter regularities kept. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem repeated_lower_scaled_slope_to_residue {Y:Flavors}(R:SquareFlavorRegular Y)
    {k:ℕ}{z t:ℂ}(T:regular Y t)
    (E:z^k*(Y 0*Y 1)^3*(1-Y 3*(Y 2)⁻¹)*(1-Y 2*Y 1)*(1-Y 3*Y 1)*
      (1-Y 2*t)*(1-Y 3*t)=
      Y 1*(Y 0-Y 1)*(Y 0-(Y 2)⁻¹)*(Y 1-(Y 2)⁻¹)*(Y 0-t)*(Y 1-t)):
    z^k*(squareResidueA Y (Y 2)⁻¹*squareResidueD Y (Y 1))*matter Y t=1:=by
  let a:=Y 0;let b:=Y 1;let c:=Y 2;let d:=Y 3
  have na0:a≠0:=R.ny 0
  have nb0:b≠0:=R.ny 1
  have A:1-c⁻¹/a=(a-c⁻¹)/a:=by field_simp [na0] <;>ring
  have B:1-c⁻¹/b=(b-c⁻¹)/b:=by field_simp [nb0] <;>ring
  have C:1-b/a=(a-b)/a:=by field_simp [na0] <;>ring
  have na:a-c⁻¹≠0:=by
    intro H;apply R.cross02
    have G:=sub_eq_zero.mp H
    change a*c=1
    rw [G,inv_mul_cancel₀ (show c≠0 from R.ny 2)]
  have nb:b-c⁻¹≠0:=by
    intro H;apply R.cross12
    have G:=sub_eq_zero.mp H
    change b*c=1
    rw [G,inv_mul_cancel₀ (show c≠0 from R.ny 2)]
  have nd:(a-t)*(b-t)≠0:=T.2
  have ab:a-b≠0:=sub_ne_zero.mpr R.lowerPair
  have at0:a-t≠0:=left_ne_zero_of_mul nd
  have bt0:b-t≠0:=right_ne_zero_of_mul nd
  change z^k*(a*b)^3*(1-d*c⁻¹)*(1-c*b)*(1-d*b)*(1-c*t)*(1-d*t)=
    b*(a-b)*(a-c⁻¹)*(b-c⁻¹)*(a-t)*(b-t) at E
  change z^k*(((1-d*c⁻¹)/((1-c⁻¹/a)*(1-c⁻¹/b)))*
    ((1-c*b)*(1-d*b)/(1-b/a)))*(a*b*((1-c*t)*(1-d*t)/((a-t)*(b-t))))=1
  rw [A,B,C]
  field_simp [na0,nb0,na,nb,ab,at0,bt0]
  apply mul_left_cancel₀ nb0
  linear_combination E

theorem repeated_lower_scaled_slope_to_K {Y:Flavors}(R:SquareFlavorRegular Y)
    {k:ℕ}{z t:ℂ}(T:regular Y t)
    (E:z^k*(Y 0*Y 1)^3*(1-Y 3*(Y 2)⁻¹)*(1-Y 2*Y 1)*(1-Y 3*Y 1)*
      (1-Y 2*t)*(1-Y 3*t)=
      Y 1*(Y 0-Y 1)*(Y 0-(Y 2)⁻¹)*(Y 1-(Y 2)⁻¹)*(Y 0-t)*(Y 1-t)):
    z^k*(-squareFlavorK Y)*matter Y t=1:=by
  have H:=repeated_lower_scaled_slope_to_residue R T E
  rw [(squareFlavorRegular_residue_products R).1] at H
  exact H

#print axioms repeated_lower_scaled_slope_to_K
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
