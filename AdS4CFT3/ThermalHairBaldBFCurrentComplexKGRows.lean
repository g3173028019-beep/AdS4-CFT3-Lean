import AdS4CFT3.ThermalHairBaldBFCurrentScalarPhysicalMaster
import AdS4CFT3.ThermalHairBaldScalarComplexKGRowsDirect

/-! # Actual complex scalar cells obey the real BF exclusion componentwise

The physical radial equation coefficients at real
growth frequency are real on the bald saddle. Any real
linear projection of the original complex scalar cells
therefore obeys the checked real master and exact strong
BF trace. Real and imaginary projections eliminate the
whole complex scalar sector, without assuming a real
basis for the actual incoming system.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Complex Real
open Polar.Flux Polar.Flux.DynamicChart
open scoped Topology

theorem realLinear_scalar_mul (L:ℂ→L[ℝ]ℝ) (a:ℝ) (u:ℂ):L ((a:ℂ)*u)=a*L u:=by
  simpa only [Complex.real_smul,smul_eq_mul] using L.map_smul a u

theorem realLinear_scalar_div (L:ℂ→L[ℝ]ℝ) (a:ℝ) (u:ℂ):L (u/(a:ℂ))=L u/a:=by
  rw [div_eq_mul_inv,mul_comm u,←Complex.ofReal_inv,realLinear_scalar_mul,div_eq_mul_inv,mul_comm]

structure CurrentBaldScalarComplexRows (lam z:ℝ) (w:ℝ→Cell):Prop where
  field : ∀r>1,HasDerivAt (fun r=>w r 3) (((1/(r^2*RealWeyl.f 1 r):ℝ):ℂ)*w r 4) r
  normal : ∀r>1,HasDerivAt (fun r=>w r 4) (((z^2*r^2/RealWeyl.f 1 r+lam-9*r^2/4:ℝ):ℂ)*w r 3) r

theorem direct_bald_complex_rows_to_current {lam z:ℝ} {w:ℝ→Cell}
    (E:DirectBaldComplexScalarRows lam z w):CurrentBaldScalarComplexRows lam z w:=by
  have F(r:ℝ):RealWeyl.f 1 r=r^2-1:=by simp [RealWeyl.f]
  exact ⟨fun r hr=>by simpa only [F] using E.field r hr,fun r hr=>by simpa only [F] using E.normal r hr⟩

theorem bald_dynamic_scalar_complex_rows {lam z:ℝ} {γ:ℂ} {w:ℝ→Cell}
    (E:Bald.Einstein (fun _=> -(9/4:ℂ)) γ lam z w):CurrentBaldScalarComplexRows lam z w:=
  direct_bald_complex_rows_to_current (direct_bald_dynamic_complex_scalar_rows E)

theorem bald_static_scalar_complex_rows {lam:ℝ} {γ:ℂ} {w:ℝ→Cell}
    (E:Bald.Static.Equations lam γ (fun _=> -(9/4:ℂ)) w):CurrentBaldScalarComplexRows lam 0 w:=
  direct_bald_complex_rows_to_current (direct_bald_static_complex_scalar_rows E)

theorem current_bald_real_projection_rows {lam z:ℝ} {w:ℝ→Cell}
    (A:CurrentBaldScalarComplexRows lam z w) (L:ℂ→L[ℝ]ℝ):
    CurrentBaldScalarRealRows lam z (fun r=>L (w r 3)) (fun r=>L (w r 4)):=by
  constructor
  · intro r hr
    have J:=L.hasFDerivAt.comp_hasDerivAt r (A.field r hr)
    change HasDerivAt (fun r=>L (w r 3)) (L (((1/(r^2*RealWeyl.f 1 r):ℝ):ℂ)*w r 4)) r at J
    rw [realLinear_scalar_mul] at J
    apply J.congr_deriv
    ring
  · intro r hr
    have J:=L.hasFDerivAt.comp_hasDerivAt r (A.normal r hr)
    change HasDerivAt (fun r=>L (w r 4)) (L (((z^2*r^2/RealWeyl.f 1 r+lam-9*r^2/4:ℝ):ℂ)*w r 3)) r at J
    rw [realLinear_scalar_mul] at J
    exact J


#print axioms current_bald_real_projection_rows

end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
