import AdS4CFT3.D4FluxActualComplexPlaneRadialEuler

/-! # Exact complex-radius moments in the true round Haar measure

Apply the checked actual tangential Green derivative identity
to x_{2a}F and x_{2a+1}F for F=∏u_i^{e_i}. Adding the two
identities and using the actual plane Euler operator gives
    (|e|+4) ∫u_a F = (e_a+1) ∫F.
This derives the complex-radius Dirichlet moments directly
from the genuine S⁷ sphere polynomial integral, independently
of the Gaussian oscillator model. The actual area remains
visible. Arbitrary repeated powers and four distinct flavors
are covered by the recurrence. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualComplexRadiusMomentRecurrence
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxActualComplexPlaneRadialEuler (Ex radius radialMon euler euler_radial radial_hom radial_step radial_zero)
open D4FluxActualHaarFourthEvenMoments (integralPoly)
open D4FluxActualHaarMonomialRecurrence (integral_constant homogeneous_derivative_moment)
open D4FluxActualHaarCoordinateGram (area)
set_option backward.isDefEq.respectTransparency false
def radialMoment (e:Ex):ℂ:=integralPoly (radialMon e)
theorem exact_plane_derivative (e:Ex) (a:Fin 4):
    pderiv (evenAxis a) (X (evenAxis a)*radialMon e)+
      pderiv (oddAxis a) (X (oddAxis a)*radialMon e)=
      C (2*((e a:ℂ)+1))*radialMon e:=by
  simp only [pderiv_mul,pderiv_X_self,one_mul]
  calc
    _=radialMon e+radialMon e+euler a (radialMon e):=by unfold euler;ring
    _=_:=by
      rw [euler_radial,show 2*((e a:ℂ)+1)=2*(e a:ℂ)+2 by ring,map_add,map_ofNat]
      ring
theorem exact_radius_recurrence (e:Ex) (a:Fin 4):
    ((e.degree:ℂ)+4)*radialMoment (e+Finsupp.single a 1)=
      ((e a:ℂ)+1)*radialMoment e:=by
  have H₁:(X (evenAxis a)*radialMon e:P).IsHomogeneous (1+2*e.degree):=
    (isHomogeneous_X _ _).mul (radial_hom e)
  have H₂:(X (oddAxis a)*radialMon e:P).IsHomogeneous (1+2*e.degree):=
    (isHomogeneous_X _ _).mul (radial_hom e)
  have E₁:=homogeneous_derivative_moment H₁ (evenAxis a)
  have E₂:=homogeneous_derivative_moment H₂ (oddAxis a)
  have E:=congrArg₂ (·+·) E₁ E₂
  rw [←map_add,←mul_add,←map_add,exact_plane_derivative] at E
  have R:X (evenAxis a)*(X (evenAxis a)*radialMon e)+
      X (oddAxis a)*(X (oddAxis a)*radialMon e)=radialMon (e+Finsupp.single a 1):=by
    rw [radial_step,radius]
    ring
  rw [R,←smul_eq_C_mul,map_smul,smul_eq_mul] at E
  change 2*((e a:ℂ)+1)*radialMoment e=(((1+2*e.degree:ℕ):ℂ)+7)*
    radialMoment (e+Finsupp.single a 1) at E
  push_cast at E
  linear_combination (-1/2:ℂ)*E
theorem radial_recurrence (e:Ex) (a:Fin 4):
    radialMoment (e+Finsupp.single a 1)=((e a:ℂ)+1)/((e.degree:ℂ)+4)*radialMoment e:=by
  have E:=exact_radius_recurrence e a
  have D:((e.degree:ℂ)+4)≠0:=by exact_mod_cast (show e.degree+4≠0 by omega)
  apply mul_left_cancel₀ D
  rw [E]
  field_simp [D]
theorem radial_moment_zero:radialMoment 0=area:=by rw [radialMoment,radial_zero,integral_constant]
end AdS4CFT3.D4FluxActualComplexRadiusMomentRecurrence
#print axioms AdS4CFT3.D4FluxActualComplexRadiusMomentRecurrence.exact_radius_recurrence
