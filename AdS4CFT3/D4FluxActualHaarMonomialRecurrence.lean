import AdS4CFT3.D4FluxActualHaarFourthEvenMoments

/-! # Exact arbitrary-degree Cartesian Haar monomial recurrence on S⁷

Use the true tangential Green identity, with constant test function.
The projected gradient of a degree-m homogeneous polynomial has
Euler term −m x_i f, while the divergence contribution is +7 x_i f.
Consequently the actual integral of its Cartesian derivative is
(m+7) times the actual integral of x_i f. On a monomial this gives
the all-degree recurrence for genuine Haar Cartesian moments
(including every odd moment and every even polarization), with the
original sphere area rather than an arbitrary probability measure. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarMonomialRecurrence
open D4FluxActualHaarFourthEvenMoments (integralPoly integralPoly_apply)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualHaarAmbientGradientEnergy (pairing_sub_right pairing_smul_right pairing_zero_right)
open D4FluxActualHaarFormGradientAdjoint (projectedDerivative scalar_gradient_green)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler homogeneous_iff scalar_monomial)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxChiralRaritaTwoFormRank (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
def moment (e:Axis→₀ℕ):ℂ:=integralPoly (monomial e 1)
theorem integral_constant:integralPoly (1:P)=area:=by
  rw [integralPoly_apply,map_one];rfl
theorem moment_zero:moment 0=area:=by simp [moment,integral_constant]
theorem homogeneous_derivative_moment {m:ℕ} {f:P}
    (hf:f.IsHomogeneous m) (i:Axis):
    integralPoly (pderiv i f)=((m:ℂ)+7)*integralPoly (X i*f):=by
  have E:=scalar_gradient_green i (1:P) f
  have H:projectedDerivative i (1:P)=0:=by
    simp [projectedDerivative,scalarEuler]
  have F:projectedDerivative i f=pderiv i f-(m:ℂ) • (X i*f):=by
    rw [projectedDerivative,(homogeneous_iff f m).mpr hf,mul_smul_comm]
  rw [H,F,map_zero,map_one,map_sub,map_smul,pairing_sub_right,pairing_smul_right] at E
  have Z:pair (0:C(Sphere,ℂ)) (evalPoly f)=0:=by simp [pair]
  rw [Z] at E
  change 0= -(integralPoly (pderiv i f)-(m:ℂ)*integralPoly (X i*f))+
      (7:ℂ)*integralPoly (X i*f) at E
  linear_combination E
theorem exact_raise_moment (e:Axis→₀ℕ) (i:Axis):
    ((e.degree:ℂ)+7)*moment (e+Finsupp.single i 1)=
      (e i:ℂ)*moment (e-Finsupp.single i 1):=by
  have E:=homogeneous_derivative_moment (isHomogeneous_monomial (1:ℂ) (n:=e.degree) rfl) i
  rw [pderiv_monomial,one_mul] at E
  have H:monomial (e-Finsupp.single i 1) (e i:ℂ)=
      (e i:ℂ) • (monomial (e-Finsupp.single i 1) 1:P):=by
    rw [smul_eq_C_mul,C_mul_monomial,mul_one]
  have G:X i*monomial e (1:ℂ)=monomial (e+Finsupp.single i 1) (1:ℂ):=by
    rw [mul_comm,monomial_add_single,pow_one]
  rw [H,G,map_smul,smul_eq_mul] at E
  exact E.symm
theorem normalized_recurrence (e:Axis→₀ℕ) (i:Axis):
    moment (e+Finsupp.single i 1)=
      (e i:ℂ)/((e.degree:ℂ)+7)*moment (e-Finsupp.single i 1):=by
  have Z:((e.degree:ℂ)+7)≠0:=by exact_mod_cast (show e.degree+7≠0 by omega)
  apply (mul_left_cancel₀ Z)
  rw [exact_raise_moment]
  field_simp [Z]
theorem first_moment (i:Axis):moment (Finsupp.single i 1)=0:=by
  have E:=exact_raise_moment (0:Axis→₀ℕ) i
  simpa using E
end AdS4CFT3.D4FluxActualHaarMonomialRecurrence
#print axioms AdS4CFT3.D4FluxActualHaarMonomialRecurrence.exact_raise_moment
#print axioms AdS4CFT3.D4FluxActualHaarMonomialRecurrence.normalized_recurrence
