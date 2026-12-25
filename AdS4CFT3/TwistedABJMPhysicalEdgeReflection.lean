import AdS4CFT3.TwistedABJMCyclicActualTransverseEdges
/-! # Exact radial-reflection law for the original microscopic edge
For unit-modulus physical chemical fugacities, reflection of a
nonzero ratio r through the unit circle is (conj r)⁻¹. Each of
the four actual normalized letters is sent to the reciprocal
of its conjugate. The constant −1 in the scalar slope law
cancels between the two positive and two negative oriented
letters. Consequently the complete physical logarithmic edge
score is reflected to minus its complex conjugate. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def radialReflect(r:ℂ):ℂ:=(conj r)⁻¹

theorem radialReflect_involutive:Function.Involutive radialReflect:=by
  intro r;simp [radialReflect,map_inv₀]

theorem normalized_letter_radial_reflect(Y:Flavors)(r:ℂ)(u:∀a,‖Y a‖=1)(a:Fin 4):
    normalizedLetter Y (radialReflect r) a=radialReflect (normalizedLetter Y r a):=by
  have H(a:Fin 4):conj (Y a)=(Y a)⁻¹:=(Complex.inv_eq_conj (u a)).symm
  fin_cases a <;>simp [normalizedLetter,radialReflect,map_div₀,map_mul,H,div_eq_mul_inv,mul_comm]

theorem inverse_chiral_slope(z:ℂ)(nz:z≠0)(safe:z≠1):
    chiralSlope z⁻¹= -1-chiralSlope z:=by
  have E:1-z⁻¹=(z-1)/z:=by field_simp [nz]
  unfold chiralSlope
  rw [E]
  field_simp [nz,sub_ne_zero.mpr safe,sub_ne_zero.mpr safe.symm] <;>ring

theorem radial_chiral_slope(z:ℂ)(nz:z≠0)(safe:z≠1):
    chiralSlope (radialReflect z)= -1-conj (chiralSlope z):=by
  have N:conj z≠0:=(map_ne_zero _).2 nz
  have S:conj z≠1:=fun e=>safe (by
    have E:=congrArg conj e
    simpa using E)
  rw [radialReflect,inverse_chiral_slope _ N S]
  simp [chiralSlope,map_div₀,map_sub]

theorem actual_edge_radial_reflection(Y:Flavors)(r:ℂ)
    (u:∀a,‖Y a‖=1)(nr:r≠0)(R:regular Y r)(S:regular Y (radialReflect r)):
    tangentEdge Y (radialReflect r)= -conj (tangentEdge Y r):=by
  have ny(a:Fin 4):Y a≠0:=by intro e;have H:=u a;rw [e,norm_zero] at H;norm_num at H
  have ln(a:Fin 4):normalizedLetter Y r a≠0:=by
    fin_cases a <;> simp [normalizedLetter,nr,ny,div_ne_zero,mul_ne_zero]
  have ls(a:Fin 4):normalizedLetter Y r a≠1:=by
    have P:powered 1 Y=Y:=funext (fun a=>pow_one (Y a))
    have Q:regular (powered 1 Y) (r^1):=by rw [P,pow_one];exact R
    simpa only [pow_one] using protected_letters_safe (d:=1) Y r Q ny a
  rw [actual_slope_orientations Y _ S ny,actual_slope_orientations Y _ R ny]
  simp only [fourSlope,orientationDifference,normalized_letter_radial_reflect Y r u,
    radial_chiral_slope _ (ln _) (ls _),map_sub,map_add]
  ring

theorem actual_unit_circle_edge_pure_imaginary(Y:Flavors)(r:ℂ)
    (u:∀a,‖Y a‖=1)(hr:‖r‖=1)(R:regular Y r):
    tangentEdge Y r= -conj (tangentEdge Y r):=by
  have nr:r≠0:=by intro h;rw [h,norm_zero] at hr;norm_num at hr
  have E:radialReflect r=r:=by rw [radialReflect,←Complex.inv_eq_conj hr,inv_inv]
  have S:regular Y (radialReflect r):=E.symm ▸ R
  simpa only [E] using actual_edge_radial_reflection Y r u nr R S

#print axioms actual_edge_radial_reflection
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
