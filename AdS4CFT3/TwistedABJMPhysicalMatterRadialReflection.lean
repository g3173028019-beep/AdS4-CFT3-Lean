import AdS4CFT3.TwistedABJMPhysicalEdgeReflection
import AdS4CFT3.TwistedABJMUnitSquareReality
/-! # Full physical matter reflection, not restricted to unit-radius ratios

At balanced unit-modulus chemical fugacities, reflection
r↦(conj r)⁻¹ exchanges the radially separated gauge
nodes under conjugation. The two actual numerator
letters acquire the factor −Y₂/conj r and −Y₃/conj r;
the denominator letters similarly acquire
−Y₀/conj r and −Y₁/conj r. Consequently both matter
regularity and the *complex* Bethe matter factor are
preserved under conjugate reflection. This complements
the already checked negative-conjugate tangent slope
reflection and is needed for the actual all-genus
antiunitary orbital sum at nontrivial unit topological
fugacity. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem numerator_letter_radial_reflection {Y r:ℂ}(u:‖Y‖=1)(nr:r≠0):
    1-Y*radialReflect r=-(Y/(conj r))*conj (1-Y*r):=by
  have n:(conj r)≠0:=(map_ne_zero _).mpr nr
  have ny:Y≠0:=by intro E;rw [E,norm_zero] at u;exact zero_ne_one u
  rw [radialReflect,map_sub,map_one,map_mul,←Complex.inv_eq_conj u]
  field_simp [n,ny] <;> ring

theorem denominator_letter_radial_reflection {Y r:ℂ}(u:‖Y‖=1)(nr:r≠0):
    Y-radialReflect r=-(Y/(conj r))*conj (Y-r):=by
  have n:(conj r)≠0:=(map_ne_zero _).mpr nr
  have ny:Y≠0:=by intro E;rw [E,norm_zero] at u;exact zero_ne_one u
  rw [radialReflect,map_sub,←Complex.inv_eq_conj u]
  field_simp [n,ny] <;> ring

theorem true_numerator_radial_reflection(Y:Flavors)(u:∀a,‖Y a‖=1){r:ℂ}(nr:r≠0):
    numerator Y (radialReflect r)=(Y 2*Y 3)/(conj r)^2*conj (numerator Y r):=by
  unfold numerator
  rw [numerator_letter_radial_reflection (u 2) nr,numerator_letter_radial_reflection (u 3) nr,map_mul]
  field_simp [show conj r≠0 from (map_ne_zero _).mpr nr] <;> ring

theorem true_denominator_radial_reflection(Y:Flavors)(u:∀a,‖Y a‖=1){r:ℂ}(nr:r≠0):
    denominator Y (radialReflect r)=(Y 0*Y 1)/(conj r)^2*conj (denominator Y r):=by
  unfold denominator
  rw [denominator_letter_radial_reflection (u 0) nr,denominator_letter_radial_reflection (u 1) nr,map_mul]
  field_simp [show conj r≠0 from (map_ne_zero _).mpr nr] <;> ring

theorem radial_reflection_regular(Y:Flavors)(u:∀a,‖Y a‖=1){r:ℂ}(nr:r≠0)(R:regular Y r):
    regular Y (radialReflect r):=by
  have ny:=unit_chemical_ne_zero u
  have N:conj r≠0:=(map_ne_zero _).mpr nr
  unfold regular
  rw [true_numerator_radial_reflection Y u nr,true_denominator_radial_reflection Y u nr]
  exact ⟨mul_ne_zero (div_ne_zero (mul_ne_zero (ny 2) (ny 3)) (pow_ne_zero 2 N))
      ((map_ne_zero _).mpr R.1),
    mul_ne_zero (div_ne_zero (mul_ne_zero (ny 0) (ny 1)) (pow_ne_zero 2 N))
      ((map_ne_zero _).mpr R.2)⟩

theorem actual_matter_radial_reflection(Y:Flavors)(u:∀a,‖Y a‖=1)(B:balanced Y){r:ℂ}
    (nr:r≠0)(R:regular Y r):
    matter Y (radialReflect r)=conj (matter Y r):=by
  have ny:=unit_chemical_ne_zero u
  have N:conj r≠0:=(map_ne_zero _).mpr nr
  have D:conj (denominator Y r)≠0:=(map_ne_zero _).mpr R.2
  have E:Y 0*Y 1*Y 2*Y 3=1:=by
    unfold balanced at B
    rw [Fin.prod_univ_four] at B
    linear_combination B
  have F:Y 2*Y 3=conj (Y 0*Y 1):=by
    rw [map_mul,←Complex.inv_eq_conj (u 0),←Complex.inv_eq_conj (u 1)]
    field_simp [ny 0,ny 1]
    linear_combination E
  unfold matter
  rw [true_numerator_radial_reflection Y u nr,true_denominator_radial_reflection Y u nr,map_mul,map_div₀]
  have G:Y 0*Y 1≠0:=mul_ne_zero (ny 0) (ny 1)
  calc
    _=(Y 2*Y 3)*(conj (numerator Y r)/conj (denominator Y r)):=by field_simp [G,ny 0,ny 1,N,D] <;>ring
    _=_:=by rw [F]

#print axioms radial_reflection_regular
#print axioms actual_matter_radial_reflection
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
