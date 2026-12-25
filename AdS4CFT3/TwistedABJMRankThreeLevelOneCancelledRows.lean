import AdS4CFT3.TwistedABJMRankThreeReducedRegularity
/-! # General level-one cancellation of the true isolated-square rows
For k=1,τ=1 the exterior mutual holonomy ratio is r=(ab)⁻¹
with a=Y₀,b=Y₁,c=Y₂,d=Y₃ and abcd=1.
Then the two inverse-argument exterior matter factors reduce to
M(d/z) and M(1/(az)). The original regularity explicitly
permits cancellation of the common linear factors of AB and CD,
giving two true quadratic-over-quadratic products and hence
a quartic scalar obstruction in z. Unlike cancellation at one
rational fixture, these identities hold throughout the genuine
balanced principal chamber. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem level_one_exterior_ratio_inverse {Y:Flavors}(ny:∀a,Y a≠0){r:ℂ}
    (T:1^3*(Y 0*Y 1)^1*r^1=1):r=(Y 0*Y 1)⁻¹:=by
  apply mul_left_cancel₀ (mul_ne_zero (ny 0) (ny 1))
  rw [mul_inv_cancel₀ (mul_ne_zero (ny 0) (ny 1))]
  simpa using T

theorem level_one_inverse_arguments {a b c d z r:ℂ}
    (na:a≠0)(nb:b≠0)(nc:c≠0)(nz:z≠0)
    (Bal:a*b*c*d=1)(T:a*b*r=1):
    r/(z*c)=d/z∧b*r/z=1/(a*z):=by
  have R:r=c*d:=by
    apply mul_left_cancel₀ (mul_ne_zero na nb)
    rw [T,mul_assoc]
    simpa only [mul_assoc] using Bal.symm
  refine ⟨?_,?_⟩
  · rw [R];field_simp [nz,nc]
  · field_simp [na,nz]
    linear_combination T

theorem regular_reduced_row_A_ne {Y:Flavors}{z r:ℂ}
    (H:rankThreeAdmissibleRatios Y z r):
    Y 0-z≠0∧Y 1-z≠0∧1-Y 2*z≠0∧1-Y 3*z≠0:=by
  have D:=H.2.2.1.2
  have N:=H.2.2.1.1
  change (Y 0-z)*(Y 1-z)≠0 at D
  change (1-Y 2*z)*(1-Y 3*z)≠0 at N
  exact ⟨left_ne_zero_of_mul D,right_ne_zero_of_mul D,left_ne_zero_of_mul N,right_ne_zero_of_mul N⟩

theorem level_one_cancelled_B_value {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y)
    {z r:ℂ}(H:rankThreeAdmissibleRatios Y z r):
    rankThreeReducedB 1 Y z=
      ((Y 0*Y 2)⁻¹*(1-Y 0*(Y 2)^2*z)*(Y 1-z))/
        ((1-Y 2*z)*(Y 1-Y 0*Y 2*z)):=by
  let a:=Y 0;let b:=Y 1;let c:=Y 2;let d:=Y 3
  have B:a*b*c*d=1:=by simpa [balanced,Fin.prod_univ_four,a,b,c,d] using Bal
  have E:1-d*(z*a*c)=(b-z)/b:=by
    apply (eq_div_iff (ny 1)).mpr
    linear_combination -z*B
  have P:a-z*a*c=a*(1-c*z):=by ring
  have Q:1-c*(z*a*c)=1-a*c^2*z:=by ring
  unfold rankThreeReducedB
  simp only [pow_one]
  change (a*c)⁻¹*(a*b*((1-c*(z*a*c))*(1-d*(z*a*c))/
    ((a-z*a*c)*(b-z*a*c))))=((a*c)⁻¹*(1-a*c^2*z)*(b-z))/
      ((1-c*z)*(b-a*c*z))
  rw [E,P,Q]
  have C:=regular_reduced_row_A_ne H
  have D:=H.2.2.2.1.2
  have nD:b-a*c*z≠0:=by
    intro F
    apply D
    change (a-z*a*c)*(b-z*a*c)=0
    rw [show b-z*a*c=b-a*c*z by ring,F,mul_zero]
  field_simp [ny 0,ny 1,ny 2,C.2.2.1,nD,a,b,c] <;>ring

theorem level_one_cancelled_inverse_rows {Y:Flavors}
    (ny:∀a,Y a≠0)(Bal:balanced Y){z r:ℂ}
    (H:rankThreeAdmissibleRatios Y z r)(T:1^3*(Y 0*Y 1)^1*r^1=1):
    rankThreeReducedC 1 1 Y z r=
      (Y 0*Y 1*(Y 2)⁻¹*(z-Y 2*Y 3)*(z-(Y 3)^2))/
        ((Y 0*z-Y 3)*(Y 1*z-Y 3))∧
    rankThreeReducedD 1 1 Y z r=
      (Y 0*(Y 1)^2*(Y 0*z-Y 2)*(Y 0*z-Y 3))/
        (((Y 0)^2*z-1)*(Y 0*Y 1*z-1)):=by
  let a:=Y 0;let b:=Y 1;let c:=Y 2;let d:=Y 3
  have B:a*b*c*d=1:=by simpa [balanced,Fin.prod_univ_four,a,b,c,d] using Bal
  have R:a*b*r=1:=by simpa [a,b] using T
  obtain ⟨U,W⟩:=level_one_inverse_arguments (ny 0) (ny 1) (ny 2) H.1 B R
  constructor
  · unfold rankThreeReducedC
    simp only [one_mul,pow_one]
    change c⁻¹*matter Y (r/(z*c))=_
    rw [U,←homogeneousLink_is_actual Y H.1]
    unfold homogeneousLink edgeNum edgeDen
    change c⁻¹*(a*b*((z-c*d)*(z-d*d)/((a*z-d)*(b*z-d))))=_
    ring
  · unfold rankThreeReducedD
    simp only [one_mul,pow_one]
    change b*matter Y (b*r/z)=_
    rw [W,←homogeneousLink_is_actual Y (mul_ne_zero (ny 0) H.1)]
    unfold homogeneousLink edgeNum edgeDen
    change b*(a*b*((a*z-c*1)*(a*z-d*1)/((a*(a*z)-1)*(b*(a*z)-1))))=_
    rw [mul_one,mul_one,show a*(a*z)=a^2*z by ring,show b*(a*z)=a*b*z by ring]
    ring

#print axioms level_one_cancelled_B_value
#print axioms level_one_cancelled_inverse_rows
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
