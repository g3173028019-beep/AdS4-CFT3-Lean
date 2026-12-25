import AdS4CFT3.TwistedABJMQuantitativeRadialEdge
import AdS4CFT3.TwistedABJMActualChiralSlopePerturbation
/-! # Full complex radial decay of the actual oriented ABJM edge slope

At physical unit flavor phases each normalized letter has modulus |t|.
For |t|<1, bound each of the four chiral slopes directly.
For |t|>1, the constant −1 in z/(1−z)=−1+1/(1−z)
cancels in the exact (+,+,−,−) orientation. This gives the whole
complex tangent edge norm, not only its real part:
  |η(t)| ≤ 4 |t|/(1−|t|) (|t|<1),
  |η(t)| ≤ 4/(|t|−1) (|t|>1).
These bounds are independent of the angular position of the four
chiral phases, and decay at both radial ends. Unit fugacities are
the physical real chemical angle chamber; regularity is retained.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex
variable {Y:Flavors}

theorem complex_one_sub_norm_lower_small(z:ℂ):1-‖z‖≤‖1-z‖:=by
  have H:1≤‖1-z‖+‖z‖:=by
    simpa only [sub_add_cancel,norm_one] using norm_add_le (1-z) z
  linarith

theorem complex_one_sub_norm_lower_large(z:ℂ):‖z‖-1≤‖1-z‖:=by
  have H:‖z‖≤‖z-1‖+1:=by
    simpa only [sub_add_cancel,norm_one] using norm_add_le (z-1) (1:ℂ)
  rw [norm_sub_rev] at H
  linarith

theorem actual_complex_edge_small_radial_bound(t:ℂ)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(R:regular Y t)(T:‖t‖<1):
    ‖tangentEdge Y t‖≤4*‖t‖/(1-‖t‖):=by
  rw [actual_slope_orientations Y t R ny]
  let f(a:Fin 4):ℂ:=chiralSlope (normalizedLetter Y t a)
  have H(a:Fin 4):‖f a‖≤‖t‖/(1-‖t‖):=by
    have D:=complex_one_sub_norm_lower_small (normalizedLetter Y t a)
    rw [normalizedLetter_unit_modulus Y t U a] at D
    exact chiral_slope_separated_magnitude_bound (sub_pos.mpr T) D
      ((normalizedLetter_unit_modulus Y t U a).le)
  change ‖orientationDifference f‖≤_
  exact (four_slope_uniform_bound f H).trans_eq (by ring)

theorem chiral_slope_large_shift_exact(z:ℂ)(nz:1-z≠0):
    chiralSlope z+1=1/(1-z):=by
  unfold chiralSlope
  field_simp [nz] <;> ring

theorem actual_complex_edge_large_radial_bound(t:ℂ)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(R:regular Y t)(T:1<‖t‖):
    ‖tangentEdge Y t‖≤4/(‖t‖-1):=by
  rw [actual_slope_orientations Y t R ny]
  let f(a:Fin 4):ℂ:=chiralSlope (normalizedLetter Y t a)+1
  have H(a:Fin 4):‖f a‖≤1/(‖t‖-1):=by
    have D:=complex_one_sub_norm_lower_large (normalizedLetter Y t a)
    rw [normalizedLetter_unit_modulus Y t U a] at D
    have nz:1-normalizedLetter Y t a≠0:=norm_pos_iff.mp ((sub_pos.mpr T).trans_le D)
    dsimp [f]
    rw [chiral_slope_large_shift_exact _ nz,norm_div,norm_one]
    exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr T) D
  have E:fourSlope Y t=orientationDifference f:=by
    unfold fourSlope orientationDifference f
    ring
  rw [E]
  exact (four_slope_uniform_bound f H).trans_eq (by ring)

theorem actual_complex_edge_two_radial_tails(t:ℂ)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(R:regular Y t):
    (‖t‖≤1/2→‖tangentEdge Y t‖≤8*‖t‖)∧
    (2≤‖t‖→‖tangentEdge Y t‖≤8/‖t‖):=by
  constructor
  · intro h
    have T:‖t‖<1:=by linarith
    apply (actual_complex_edge_small_radial_bound t U ny R T).trans
    rw [div_le_iff₀ (sub_pos.mpr T)]
    nlinarith [norm_nonneg t,mul_nonneg (norm_nonneg t) (show 0≤1/2-‖t‖ by linarith)]
  · intro h
    have T:1<‖t‖:=by linarith
    apply (actual_complex_edge_large_radial_bound t U ny R T).trans
    have P:0<‖t‖:=by linarith
    rw [div_le_div_iff₀ (sub_pos.mpr T) P]
    linarith

#print axioms actual_complex_edge_small_radial_bound
#print axioms actual_complex_edge_large_radial_bound
#print axioms actual_complex_edge_two_radial_tails
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
