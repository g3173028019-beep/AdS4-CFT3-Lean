import AdS4CFT3.ThermalHairPolarAdjointCurrent

/-!
# Differentiating the Einstein current along physical radial curves

All radial functions are complexified only after taking the true
real-radius derivative. The constraints are complex bilinear (not a
Hermitian spectral pairing), so there is no conjugation in the
contraction or its derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton

theorem coeff_jets {R D S Z P V : ℝ→ℂ} {x : ℝ} {dr dd ds dZ dp dV : ℂ}
    (jr : HasDerivAt R dr x) (jd : HasDerivAt D dd x) (js : HasDerivAt S ds x)
    (je : HasDerivAt Z dZ x) (jp : HasDerivAt P dp x) (jv : HasDerivAt V dV x) (γ lam z : ℂ) :
    HasDerivAt (fun t=>covector (R t) (D t) (S t) (Z t) (P t) (V t) γ lam z)
      (directional (R x) (D x) (S x) (Z x) (P x) (V x) dr dd ds dZ dp dV γ lam z) x := by
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i
  · apply (((hasDerivAt_const x (z:ℂ)).fun_mul js).fun_mul ((((jr.fun_mul je).fun_add ((hasDerivAt_const x (lam:ℂ)).fun_mul jd)).fun_add ((hasDerivAt_const x (-2:ℂ)).fun_mul js)).fun_add (((((hasDerivAt_const x (2:ℂ)).fun_mul (hasDerivAt_const x (γ:ℂ))).fun_mul (jr.fun_mul jr)).fun_mul (jp.fun_mul jp)).fun_mul js))).congr_deriv
    dsimp [directional,slope0]; ring
  · apply (js.fun_mul (((((hasDerivAt_const x (lam:ℂ)).fun_mul jd).fun_mul je).div_const (2:ℂ)).fun_add (((hasDerivAt_const x (2:ℂ)).fun_mul jr).fun_mul ((hasDerivAt_const x (z:ℂ)).fun_mul (hasDerivAt_const x (z:ℂ)))))).congr_deriv
    dsimp [directional,slope1]; ring
  · apply ((hasDerivAt_const x (z:ℂ)).fun_mul (((((jr.fun_mul jr).fun_mul (je.fun_mul je)).fun_sub ((((hasDerivAt_const x (2:ℂ)).fun_mul jr).fun_mul js).fun_mul je)).fun_sub (((hasDerivAt_const x (4:ℂ)).fun_mul (jr.fun_mul jr)).fun_mul ((hasDerivAt_const x (z:ℂ)).fun_mul (hasDerivAt_const x (z:ℂ))))).fun_sub ((((hasDerivAt_const x (2:ℂ)).fun_mul js).fun_mul jd).fun_mul ((hasDerivAt_const x (lam:ℂ)).fun_add (hasDerivAt_const x (2:ℂ)))))).congr_deriv
    dsimp [directional,slope2]; ring
  · apply ((hasDerivAt_const x (z:ℂ)).fun_mul ((((((((hasDerivAt_const x (4:ℂ)).fun_mul (hasDerivAt_const x (γ:ℂ))).fun_mul (jr.fun_mul jr)).fun_mul js).fun_mul jd).fun_mul jv).fun_sub (((((hasDerivAt_const x (8:ℂ)).fun_mul (hasDerivAt_const x (γ:ℂ))).fun_mul jr).fun_mul (js.fun_mul js)).fun_mul jp)).fun_sub ((((((hasDerivAt_const x (2:ℂ)).fun_mul (hasDerivAt_const x (γ:ℂ))).fun_mul (jr.fun_mul jr)).fun_mul js).fun_mul jp).fun_mul je))).congr_deriv
    dsimp [directional,slope3]; ring
  · apply (((((hasDerivAt_const x (-4:ℂ)).fun_mul (hasDerivAt_const x (γ:ℂ))).fun_mul (hasDerivAt_const x (z:ℂ))).fun_mul js).fun_mul jp).congr_deriv
    dsimp [directional,slope4]; ring

theorem contraction_jet {a w : ℝ→Vec} {x : ℝ} {a' w' : Vec}
    (A : HasDerivAt a a' x) (W : HasDerivAt w w' x) :
    HasDerivAt (fun t=>contracted (a t) (w t))
      (contracted a' (w x)+contracted (a x) w') x := by
  have j (i : Fin 5):=(hasDerivAt_pi.mp A i).fun_mul (hasDerivAt_pi.mp W i)
  apply (((((j 0).fun_add (j 1)).fun_add (j 2)).fun_add (j 3)).fun_add (j 4)).congr_deriv
  dsimp [contracted];ring

#print axioms coeff_jets
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
