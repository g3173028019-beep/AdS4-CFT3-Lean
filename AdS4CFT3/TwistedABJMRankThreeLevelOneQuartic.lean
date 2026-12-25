import AdS4CFT3.TwistedABJMRankThreeLevelOneCancelledRows
/-! # A universal physical quartic obstruction at k=τ=1
After cancelling only the explicitly matter-regular common
linear factors, equality of the two products of true exterior
rows is a degree-four equation with polynomial dependence on
the four chemical fugacities. This is valid at all nonzero
balanced chemical parameters and the actual Cartan exterior
ratio r, not just the rational physical sample. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

def levelOneSquareQuartic(Y:Flavors)(z:ℂ):ℂ:=
  (1-Y 3*z)*(1-Y 0*(Y 2)^2*z)*(Y 1*z-Y 3)*((Y 0)^2*z-1)-
    Y 0*Y 1*(z-(Y 3)^2)*(Y 0*z-Y 2)*(Y 0-z)*(Y 1-Y 0*Y 2*z)

theorem level_one_B_den_nonzero {Y:Flavors}{z r:ℂ}
    (H:rankThreeAdmissibleRatios Y z r):Y 1-Y 0*Y 2*z≠0:=by
  intro E
  apply H.2.2.2.1.2
  change (Y 0-z*Y 0*Y 2)*(Y 1-z*Y 0*Y 2)=0
  rw [show Y 1-z*Y 0*Y 2=Y 1-Y 0*Y 2*z by ring,E,mul_zero]

theorem level_one_inverse_den_nonzero {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y)
    {z r:ℂ}(H:rankThreeAdmissibleRatios Y z r)(T:1^3*(Y 0*Y 1)^1*r^1=1):
    Y 0*z-Y 3≠0∧Y 1*z-Y 3≠0∧(Y 0)^2*z-1≠0∧Y 0*Y 1*z-1≠0:=by
  have B:Y 0*Y 1*Y 2*Y 3=1:=by simpa [balanced,Fin.prod_univ_four] using Bal
  have R:Y 0*Y 1*r=1:=by simpa using T
  obtain ⟨U,W⟩:=level_one_inverse_arguments (ny 0) (ny 1) (ny 2) H.1 B R
  have C:=H.2.2.2.2.1
  rw [U] at C
  have C':regularEdge Y z (Y 3):=regular_homogeneous_edge H.1 C
  have D:=H.2.2.2.2.2.1
  rw [W] at D
  have D':regularEdge Y (Y 0*z) 1:=regular_homogeneous_edge (mul_ne_zero (ny 0) H.1) D
  have C2:=C'.2
  have D2:=D'.2
  change (Y 0*z-Y 3)*(Y 1*z-Y 3)≠0 at C2
  change (Y 0*(Y 0*z)-1)*(Y 1*(Y 0*z)-1)≠0 at D2
  rw [show Y 0*(Y 0*z)=(Y 0)^2*z by ring,show Y 1*(Y 0*z)=Y 0*Y 1*z by ring] at D2
  exact ⟨left_ne_zero_of_mul C2,right_ne_zero_of_mul C2,left_ne_zero_of_mul D2,right_ne_zero_of_mul D2⟩

theorem level_one_actual_AB_cancelled {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y)
    {z r:ℂ}(H:rankThreeAdmissibleRatios Y z r):
    rankThreeReducedA Y z*rankThreeReducedB 1 Y z=
      (Y 1*(Y 2)⁻¹*(1-Y 3*z)*(1-Y 0*(Y 2)^2*z))/
        ((Y 0-z)*(Y 1-Y 0*Y 2*z)):=by
  have A:=regular_reduced_row_A_ne H
  have B:=level_one_B_den_nonzero H
  rw [level_one_cancelled_B_value ny Bal H]
  unfold rankThreeReducedA matter numerator denominator
  field_simp [ny 0,ny 2,A.1,A.2.1,A.2.2.1,B]
  <;>ring

theorem level_one_actual_CD_cancelled {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y)
    {z r:ℂ}(H:rankThreeAdmissibleRatios Y z r)(T:1^3*(Y 0*Y 1)^1*r^1=1):
    rankThreeReducedC 1 1 Y z r*rankThreeReducedD 1 1 Y z r=
      (Y 0*(Y 1)^2*(Y 2)⁻¹*(z-(Y 3)^2)*(Y 0*z-Y 2))/
        ((Y 1*z-Y 3)*((Y 0)^2*z-1)):=by
  obtain ⟨C,D⟩:=level_one_cancelled_inverse_rows ny Bal H T
  obtain ⟨E,F,G,J⟩:=level_one_inverse_den_nonzero ny Bal H T
  have B:Y 0*Y 1*Y 2*Y 3=1:=by simpa [balanced,Fin.prod_univ_four] using Bal
  have YZ:z-Y 2*Y 3=(Y 0*Y 1*z-1)/(Y 0*Y 1):=by
    apply (eq_div_iff (mul_ne_zero (ny 0) (ny 1))).mpr
    linear_combination -B
  rw [C,D,YZ]
  field_simp [ny 0,ny 1,ny 2,E,F,G,J]
  <;>ring

theorem level_one_actual_square_quartic_zero {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y)
    {z r:ℂ}(H:rankThreeAdmissibleRatios Y z r)(T:1^3*(Y 0*Y 1)^1*r^1=1)
    (P:rankThreeReducedA Y z*rankThreeReducedB 1 Y z=
      rankThreeReducedC 1 1 Y z r*rankThreeReducedD 1 1 Y z r):
    levelOneSquareQuartic Y z=0:=by
  have A:=regular_reduced_row_A_ne H
  have B:=level_one_B_den_nonzero H
  obtain ⟨_,C,D,_⟩:=level_one_inverse_den_nonzero ny Bal H T
  rw [level_one_actual_AB_cancelled ny Bal H,level_one_actual_CD_cancelled ny Bal H T] at P
  unfold levelOneSquareQuartic
  have E:=(div_eq_div_iff (mul_ne_zero A.1 B) (mul_ne_zero C D)).mp P
  apply mul_left_cancel₀ (mul_ne_zero (ny 1) (inv_ne_zero (ny 2)))
  linear_combination E

#print axioms level_one_actual_square_quartic_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
