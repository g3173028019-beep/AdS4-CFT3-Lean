import AdS4CFT3.DiskQESAngularDualVariationGap

/-!
# Exact derivative of physical dual cost along a subcritical current line
The derivative of the true complementary square-root
density b_t(j+s w) is its physical inverse gradient
contracted with the test current. On a line of uniform
positive gap it is bounded by a genuine product of
L² magnitudes divided by the square root gap.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualAreaDualLineForce (t j k r a s : ℝ):ℝ:=
  ((j+s*r)*r+(k+s*a)*a)/sqrt (1-t^2*((j+s*r)^2+(k+s*a)^2))

theorem actual_area_dual_line_derivative {t : ℝ} (T : 0<t) (j k r a s : ℝ)
    (J : 0<1-t^2*((j+s*r)^2+(k+s*a)^2)):
    HasDerivAt (fun c:ℝ=>exactAreaDualDensity t (j+c*r) (k+c*a)) (actualAreaDualLineForce t j k r a s) s := by
  have R:HasDerivAt (fun x:ℝ=>j+x*r) r s:=by simpa using ((hasDerivAt_id s).mul_const r).const_add j
  have U:HasDerivAt (fun x:ℝ=>k+x*a) a s:=by simpa using ((hasDerivAt_id s).mul_const a).const_add k
  have P:=hasDerivAt_const s (1:ℝ) |>.sub ((((R.pow 2).add (U.pow 2)).const_mul (t^2)))
  have A:HasDerivAt (fun x:ℝ=>1-t^2*((j+x*r)^2+(k+x*a)^2))
      (0-t^2*(2*(j+s*r)*r+2*(k+s*a)*a)) s:=by
    convert P using 1 <;> simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,Pi.add_apply,Pi.sub_apply] <;> try rfl
  have B:=A.sqrt J.ne'
  have C:HasDerivAt (fun c:ℝ=>exactAreaDualDensity t (j+c*r) (k+c*a))
      ((0-(0-t^2*(2*(j+s*r)*r+2*(k+s*a)*a))/(2*sqrt (1-t^2*((j+s*r)^2+(k+s*a)^2))))/t^2) s:=
    ((hasDerivAt_const s (1:ℝ)).sub B).div_const _
  apply C.congr_deriv
  unfold actualAreaDualLineForce
  field_simp [T.ne',(sqrt_pos.mpr J).ne']
  <;>ring

theorem actual_area_dual_line_force_bound {t j k r a s δ : ℝ} (D : 0<δ)
    (G : δ≤1-t^2*((j+s*r)^2+(k+s*a)^2)) (S : |s|≤1):
    |actualAreaDualLineForce t j k r a s|≤
      (((|j|+|r|)*|r|+(|k|+|a|)*|a|))/sqrt δ := by
  have Q:0<sqrt (1-t^2*((j+s*r)^2+(k+s*a)^2)):=sqrt_pos.mpr (D.trans_le G)
  have P:|j+s*r|≤|j|+|r|:=(abs_add_le _ _).trans (by
    rw [abs_mul];nlinarith only [mul_le_mul_of_nonneg_right S (abs_nonneg r)])
  have R:|k+s*a|≤|k|+|a|:=(abs_add_le _ _).trans (by
    rw [abs_mul];nlinarith only [mul_le_mul_of_nonneg_right S (abs_nonneg a)])
  have A:|(j+s*r)*r+(k+s*a)*a|≤(|j|+|r|)*|r|+(|k|+|a|)*|a|:=by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right P (abs_nonneg r)) (mul_le_mul_of_nonneg_right R (abs_nonneg a))
  unfold actualAreaDualLineForce
  rw [abs_div,abs_of_pos Q]
  exact (div_le_div_of_nonneg_right A Q.le).trans (div_le_div_of_nonneg_left (by positivity)
    (sqrt_pos.mpr D) (sqrt_le_sqrt G))

#print axioms actual_area_dual_line_derivative
end AdS4CFT3.DiskQES.Angular
