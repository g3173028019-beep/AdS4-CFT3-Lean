import AdS4CFT3.TwistedABJMClosedSquareFlavorSimplification
/-! # Actual residue condition for a duplicated upper square root
At the first square upper ratio z, the lower roots are Y₂z,
z/Y₀, and z/t for the regular exterior lower label. Dividing
the true derivative identity by z⁵ gives the scaled scalar
equation below. Its normalized form is τ z^k K M(t)=1,
with the sign +K and the original topological prefactor.
All denominators are kept nonzero by physical matter
regularity and the genuine balanced distinct flavor data. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem repeated_upper_scaled_slope_to_K {Y:Flavors}(R:SquareFlavorRegular Y)
    {k:ℕ}{τ z t:ℂ}(nt:t≠0)(T:regular Y t)
    (E:τ*z^k*(Y 0*Y 1)^3*Y 2*(Y 2-Y 3)*
      ((Y 0)⁻¹-Y 2)*((Y 0)⁻¹-Y 3)*(t⁻¹-Y 2)*(t⁻¹-Y 3)=
      (Y 1*(Y 0)⁻¹-1)*(Y 0*Y 2-1)*(Y 1*Y 2-1)*(Y 0*t⁻¹-1)*(Y 1*t⁻¹-1)):
    τ*z^k*squareFlavorK Y*matter Y t=1:=by
  let a:=Y 0;let b:=Y 1;let c:=Y 2;let d:=Y 3
  have na:a≠0:=R.ny 0
  have nb:b≠0:=R.ny 1
  have nc:c≠0:=R.ny 2
  have nD:(a-t)*(b-t)≠0:=T.2
  have nAB:a-b≠0:=sub_ne_zero.mpr R.lowerPair
  have P:a*c-1≠0:=sub_ne_zero.mpr R.cross02
  have Q:b*c-1≠0:=sub_ne_zero.mpr R.cross12
  have A:a⁻¹-c=(1-a*c)/a:=by field_simp [na] <;>ring
  have B:a⁻¹-d=(1-a*d)/a:=by field_simp [na] <;>ring
  have C:t⁻¹-c=(1-c*t)/t:=by field_simp [nt] <;>ring
  have D:t⁻¹-d=(1-d*t)/t:=by field_simp [nt] <;>ring
  have F:b*a⁻¹-1=(b-a)/a:=by field_simp [na] <;>ring
  have G:a*t⁻¹-1=(a-t)/t:=by field_simp [nt] <;>ring
  have H:b*t⁻¹-1=(b-t)/t:=by field_simp [nt] <;>ring
  change τ*z^k*(a*b)^3*c*(c-d)*(a⁻¹-c)*(a⁻¹-d)*(t⁻¹-c)*(t⁻¹-d)=
    (b*a⁻¹-1)*(a*c-1)*(b*c-1)*(a*t⁻¹-1)*(b*t⁻¹-1) at E
  rw [A,B,C,D,F,G,H] at E
  field_simp [na,nt] at E
  have Z:τ*z^k*
      (squareResidueA Y (Y 2)⁻¹*squareResidueC Y (Y 0))*matter Y t=1:=by
    have AA:squareResidueA Y (Y 2)⁻¹=zeroSquareResidue a b c d:=by rfl
    have CC:squareResidueC Y (Y 0)=poleSquareResidue a b c d:=by rfl
    rw [AA,CC,zero_square_residue_fraction a b c d na nb nc,pole_square_residue_fraction a b c d nb]
    unfold matter numerator denominator
    change τ*z^k*((a*b*c*(c-d)/((a*c-1)*(b*c-1)))*
      (((a*c-1)*(a*d-1)*b)/(b-a)))*(a*b*((1-c*t)*(1-d*t)/((a-t)*(b-t))))=1
    have nbA:b-a≠0:=sub_ne_zero.mpr R.lowerPair.symm
    rw [div_mul_div_comm]
    simp only [←mul_div_assoc]
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff nD).mpr
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero P Q) nbA)).mpr
    simp only [one_mul]
    linear_combination E
  rw [(squareFlavorRegular_residue_products R).2.2.1] at Z
  exact Z

#print axioms repeated_upper_scaled_slope_to_K
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
