import AdS4CFT3.TwistedFaedoSphereSimpleCrossing
/-! # Exact magnetic response of the complete genus-zero index
Not merely the sector-difference slope: after the one-loop and magnetic
normalizations are restored, the fugacity susceptibility at the symmetric
point is rational and affine in the integral magnetic flux. -/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex Real

def spherePref (n:ℤ)(y:ℂ):=
  (-1:ℂ)^(n+1)*I/((Real.sqrt 3:ℝ)*(1-y)^4*(1+y)^2)*
    y^(9*n-1)/(1+y+y^2)^(3*n-1)

theorem symmetric_normalization (n:ℤ):spherePref n I=1/(8*(Real.sqrt 3:ℝ)):=by
  have u:1+I+I^2=I:=by rw [I_sq];ring
  have v:(1-I)^4*(1+I)^2 = -8*I:=by ring_nf; simp [I_sq]; ring
  have p:(I:ℂ)^(9*n-1)/I^(3*n-1)=(-1:ℂ)^n:=by
    rw [←zpow_sub₀ I_ne_zero,show 9*n-1-(3*n-1)=(2:ℤ)*(3*n) by ring,zpow_mul]
    rw [show (I:ℂ)^(2:ℤ)= -1 by norm_cast;exact I_sq,show (3:ℤ)*n=n+2*n by ring,
      zpow_add₀ (by norm_num),zpow_mul];norm_num
  have sign:((-1:ℂ)^n)^2=1:=by rw [←zpow_natCast,←zpow_mul,mul_comm,zpow_mul];norm_num
  have r:((Real.sqrt 3:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num:0<(3:ℝ))).ne'
  unfold spherePref;rw [u,mul_div_assoc,p,mul_assoc (Real.sqrt 3:ℂ),v,zpow_add₀ (by norm_num)]
  field_simp [r,I_ne_zero];linear_combination sign

theorem full_sphere_fugacity_susceptibility (n:ℤ):
    HasDerivAt (fun y:ℂ=>published49 y n) ((3-6*(n:ℂ))/4) I := by
  obtain ⟨dn,un,yn,_,_⟩:=published49_regular_at_i
  have r:((Real.sqrt 3:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num:0<(3:ℝ))).ne'
  have Y:DifferentiableAt ℂ (fun y:ℂ=>y) I:=differentiableAt_id
  have O:DifferentiableAt ℂ (fun _:ℂ=>(1:ℂ)) I:=differentiableAt_const _
  have R:DifferentiableAt ℂ (fun _:ℂ=>((Real.sqrt 3:ℝ):ℂ)) I:=differentiableAt_const _
  have A:DifferentiableAt ℂ (fun _:ℂ=>(-1:ℂ)^(n+1)*I) I:=differentiableAt_const _
  have de:= (R.mul ((O.sub Y).pow 4)).mul ((O.add Y).pow 2)
  have base:= (O.add Y).add (Y.pow 2)
  have P:DifferentiableAt ℂ (spherePref n) I:=
    (((A.div de dn).mul (Y.zpow (Or.inl yn))).div
      (base.zpow (Or.inl un)) (zpow_ne_zero _ un))
  have nz:spherePref n I≠0:=by rw [symmetric_normalization];exact one_div_ne_zero (mul_ne_zero (by norm_num) r)
  have zero:sphereDifference n I=0:=(mul_eq_zero.mp (show spherePref n I*sphereDifference n I=0 from published49_symmetric_fixture n)).resolve_left nz
  have E:=P.hasDerivAt.mul (sphere_difference_derivative n)
  apply E.congr_deriv
  rw [zero,mul_zero,zero_add,symmetric_normalization];push_cast;field_simp [r];ring

#print axioms full_sphere_fugacity_susceptibility
end AdS4CFT3.Twisted.FaedoSphere

