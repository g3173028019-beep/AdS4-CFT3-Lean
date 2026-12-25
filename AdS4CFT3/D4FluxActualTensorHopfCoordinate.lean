import AdS4CFT3.D4FluxActualTensorHighestHopfCharacter

/-! # Actual linear Hopf coordinate substitution and its derivative

The real rotation matrices are the same on the Cartesian
polynomial coordinates and covariant slots. In particular
the polynomial pullback acts by a linear orthogonal coordinate
substitution. The full polynomial chain rule is verified by
induction on the ring, preparing equivariance of the actual
tensor normal/divergence/trace maps. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHopfCoordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualNullCoframeTransform (Coframe realCov evenAxis oddAxis nullX null_even null_odd
  axis_cases plane positive weight_even weight_odd)
open D4FluxActualFormHopfPullback
open D4FluxActualTensorHighestHopfCharacter (rotEntry)
open MvPolynomial

theorem poly_even (t:ℝ) (a:Fin 4):
    polyRotate t (X (evenAxis a))=(Real.cos t:ℂ) • X (evenAxis a)-(Real.sin t:ℂ) • X (oddAxis a):=by
  have E:X (evenAxis a)=(1/2:ℂ) • (nullX (evenAxis a)+nullX (oddAxis a)):=by
    simp only [nullX,null_even X,null_odd X]
    module
  conv_lhs => rw [E,map_smul,map_add,polyRotate_null,polyRotate_null,weight_even,weight_odd,phase_plus,phase_minus]
  simp only [nullX,null_even X,null_odd X,smul_add,smul_sub,smul_smul]
  have Q:Complex.I^2= -1:=by rw [pow_two,Complex.I_mul_I]
  match_scalars <;>ring_nf <;> (try simp only [Q]) <;>ring
theorem poly_odd (t:ℝ) (a:Fin 4):
    polyRotate t (X (oddAxis a))=(Real.cos t:ℂ) • X (oddAxis a)+(Real.sin t:ℂ) • X (evenAxis a):=by
  have E:X (oddAxis a)=(-Complex.I/2) • (nullX (evenAxis a)-nullX (oddAxis a)):=by
    simp only [nullX,null_even X,null_odd X,smul_sub,smul_add,smul_smul]
    have Q:Complex.I^2= -1:=by rw [pow_two,Complex.I_mul_I]
    match_scalars <;>ring_nf <;> (try simp only [Q]) <;>ring
  conv_lhs => rw [E,map_smul,map_sub,polyRotate_null,polyRotate_null,weight_even,weight_odd,phase_plus,phase_minus]
  simp only [nullX,null_even X,null_odd X,smul_add,smul_sub,smul_smul]
  have Q:Complex.I^2= -1:=by rw [pow_two,Complex.I_mul_I]
  match_scalars <;>ring_nf <;> (try simp only [Q]) <;>ring
theorem realCov_poly (a:Axis):(∑i:Axis,C (realCov a i)*X i)=X a:=by
  rw [Finset.sum_eq_single a]
  · simp [realCov,D4FluxActualAmbientExteriorForms.basis]
  · intro i _ h
    simp [realCov,D4FluxActualAmbientExteriorForms.basis,Pi.single_eq_of_ne h]
  · simp
theorem rot_polynomial (t:ℝ) (a:Axis):
    polyRotate t (X a)=∑i:Axis,C (rotEntry t i a)*X i:=by
  have H:=axis_cases a
  by_cases h:positive a
  · rw [if_pos h] at H
    rw [←H,poly_even]
    simp only [rotEntry,covRotate_even,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,
      sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,realCov_poly,smul_eq_C_mul]
  · rw [if_neg h] at H
    rw [←H,poly_odd]
    simp only [rotEntry,covRotate_odd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,
      add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,realCov_poly,smul_eq_C_mul]
theorem derivative_coordinate (t:ℝ) (i a:Axis):pderiv i (polyRotate t (X a))=C (rotEntry t i a):=by
  rw [rot_polynomial,map_sum]
  simp only [pderiv_C_mul,pderiv_X,Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h;simp [h]
  · simp
theorem polynomial_chain (t:ℝ) (i:Axis) (f:P):
    pderiv i (polyRotate t f)=∑a:Axis,C (rotEntry t i a)*polyRotate t (pderiv a f):=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp [polyRotate_C]
  | add f g hf hg=>
    simp only [map_add,hf,hg,mul_add,Finset.sum_add_distrib]
  | mul_X f j hf=>
    simp only [map_mul,pderiv_mul,hf,derivative_coordinate,pderiv_X,Pi.single_apply,
      map_add,mul_add,Finset.sum_add_distrib]
    have E:(∑a:Axis,C (rotEntry t i a)*polyRotate t (pderiv a f))*polyRotate t (X j)=
        ∑a:Axis,C (rotEntry t i a)*(polyRotate t (pderiv a f)*polyRotate t (X j)):=by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl;intro a _
      ring
    rw [E]
    have F:(∑a:Axis,C (rotEntry t i a)*(polyRotate t f*polyRotate t (if j=a then 1 else 0)))=
        polyRotate t f*C (rotEntry t i j):=by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro a _ h;simp [h,Ne.symm h]
      · simp
    rw [F]
end D4FluxActualTensorHopfCoordinate
#print axioms AdS4CFT3.D4FluxActualTensorHopfCoordinate.polynomial_chain
