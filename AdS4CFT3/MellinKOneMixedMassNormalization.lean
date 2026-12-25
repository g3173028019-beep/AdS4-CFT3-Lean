import AdS4CFT3.MellinKOneOddMixedSpectrum
import AdS4CFT3.MellinKOneFiniteContactFrame
/-!
# The independent sphere susceptibility in the same finite-part units

Inputs: the interacting k=1 and k=2 mass-derivative expansion of
log Z at c_T^(-8/3), and the k^(-2/3) vertex conversion for one R⁴
insertion. The 1456 term cancels *exactly* against the rescaled
orbifold susceptibility. The sign and size of the surviving regular
term are independent of the reported scalar anomalous dimension.
-/
namespace AdS4CFT3.MellinKOneMixedMassNormalization
open Real
open MellinKOneOddMixedSpectrum (unitOne vertex_units)
noncomputable section

def sphere1:ℝ:=(1456+225*π^2)/(36*(6*π)^(2/3:ℝ))
def sphere2:ℝ:=(91/9:ℝ)*(2/(3*π))^(2/3:ℝ)
def orbifold:ℝ:=(2:ℝ)^(2/3:ℝ)
def unitTwo:ℝ:=(2/3:ℝ)^(2/3:ℝ)/π^(8/3:ℝ)

theorem pi_graded:π^(8/3:ℝ)=π^(2/3:ℝ)*π^2:=by
  rw [show (8/3:ℝ)=2/3+2 by norm_num,Real.rpow_add pi_pos]
  norm_num

theorem common_denominator:(6*π)^(2/3:ℝ)*unitOne*π^2=2:=by
  have P:(2:ℝ)^(2/3:ℝ)*(2:ℝ)^(1/3:ℝ)=2:=by
    rw [←Real.rpow_add (by norm_num),show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one]
  unfold unitOne
  rw [pi_graded,Real.mul_rpow (by norm_num) pi_nonneg,
    show (6:ℝ)=2*3 by norm_num,Real.mul_rpow (by norm_num) (by norm_num)]
  field_simp (disch:=positivity) <;> linear_combination P

theorem first_sphere:sphere1=unitOne*((182/9)*π^2+(25/8)*π^4):=by
  apply (div_eq_iff (by positivity:36*(6*π)^(2/3:ℝ)≠0)).2
  linear_combination (-(728:ℝ)-225/2*π^2)*common_denominator

theorem second_sphere:sphere2=(91/9)*unitTwo*π^2:=by
  unfold sphere2 unitTwo
  rw [pi_graded,Real.div_rpow (by norm_num:0≤(2:ℝ)) (by positivity:0≤3*π),
    Real.mul_rpow (by norm_num) pi_nonneg,Real.div_rpow (by norm_num:0≤(2:ℝ)) (by norm_num:0≤(3:ℝ))]
  field_simp (disch:=positivity) <;> ring

theorem difference : sphere1-orbifold*sphere2=(25/8)*π^4*unitOne:=by
  rw [first_sphere,second_sphere,
    show orbifold*((91/9)*unitTwo*π^2)=(91/9)*(orbifold*unitTwo)*π^2 by ring,
    show orbifold*unitTwo=2*unitOne from vertex_units]
  ring

/-- The sphere *alone* sees the same effective pure-M⁴ component
that the scalar comparison sees, using its independently specified
mass derivative response. We do not infer that all unprojected finite
nonlocal terms vanish. -/
theorem independent_contact_projection:
    sphere1-orbifold*sphere2=(MellinKOneFiniteContactFrame.mass
      (MellinKOneFiniteContactFrame.lone 5600):ℝ)*π^4*unitOne:=by
  rw [difference,MellinKOneFiniteContactFrame.compatibility.2.2.2.2.1]
  norm_num
#print axioms difference
end
end AdS4CFT3.MellinKOneMixedMassNormalization
