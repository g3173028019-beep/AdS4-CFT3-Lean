import AdS4CFT3.ThermalHairPolarFiveFlow
import AdS4CFT3.ThermalHairPolarAdjointCurrent

/-!
# The polynomial current is exactly the residual of the t–r Einstein equation

The adjoint ODE is useful only if it propagates the actual Einstein residual,
not a convenient auxiliary invariant. Here its exact (nonzero) conversion
factor is Zr²S. The five-matrix algebra uses Z, whereas the geometric Einstein
input uses D′ and S′ separately; the original lapse identity identifies them.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton

theorem speed_slope {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) {r : ℝ} (e : R<r) :
    deriv S r=qOrbitSlope D S r-γ*r*(deriv φ r)^2*S r := by
  unfold qOrbitSlope;rw [A.logLapse r e];ring

theorem metric_coupling_simplifies {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (V : ℝ):
    scalarMetricCoupling D S (deriv φ) V r=r^2*(deriv φ r*qOrbitSlope D S r-D r*V) := by
  unfold scalarMetricCoupling baseFlux logDensitySlope qOrbitSlope
  field_simp [(A.speed r e).ne',(A.lapse r e).ne'];ring

theorem slope_matches {r d s Z : ℝ} (rn : r≠0) (dn : d≠0) (sn : s≠0) (en : Z≠0)
    (p vp γ lam : ℝ) (z : ℂ) (w : Vec) :
    compactSlope d s (d*γ*r*p^2) r lam γ p vp Z z w=
      transverseSlope r d s Z p vp γ lam z w := by
  dsimp [compactSlope,scalarSlope,hamiltonianSource,transverseSlope]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr dn,
    Complex.ofReal_ne_zero.mpr sn,Complex.ofReal_ne_zero.mpr en] <;> ring

theorem actual_flow_matches {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (en : qOrbitSlope D S r≠0) (z : ℂ) (w : Vec) :
    flowOn g γ lam D S φ z r w=vectorField r (D r) (S r) (qOrbitSlope D S r) (deriv φ r:ℝ)
      (qPotentialD g (φ r)) (profileMass g (φ r)) γ lam z w := by
  have d:deriv D r=D r*γ*r*(deriv φ r)^2:=by
    have h:=(div_eq_iff (A.lapse r e).ne').mp (A.logLapse r e);linear_combination h
  dsimp only [flowOn,flow,vectorField]
  rw [d,slope_matches (A.radius.trans e).ne' (A.lapse r e).ne' (A.speed r e).ne' en,
    metric_coupling_simplifies A e]
  unfold packFive scalarSlope
  push_cast;rfl

theorem residual_conversion {r d s Z : ℝ} (rn : r≠0) (dn : d≠0) (sn : s≠0) (en : Z≠0)
    (p V γ lam : ℝ) (z : ℂ) (w : Vec) :
    contracted (covector r d s Z p V γ lam z) w=
      (Z:ℂ)*(r:ℂ)^2*(s:ℂ)*retained d s (d*γ*r*p^2) (Z-γ*r*p^2*s) r lam γ p V Z z w := by
  unfold retained
  rw [slope_matches rn dn sn en]
  dsimp [contracted,covector,row0,row1,row2,row3,row4,offDiagonalConstraint,orbitAlpha,transverseSlope]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr dn,
    Complex.ofReal_ne_zero.mpr sn,Complex.ofReal_ne_zero.mpr en] <;> ring

theorem actual_retained_constraint {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (en : qOrbitSlope D S r≠0) (z : ℂ) (w : Vec) :
    contracted (covector r (D r) (S r) (qOrbitSlope D S r) (deriv φ r:ℝ) (qPotentialD g (φ r)) γ lam z) w=0 ↔
    retained (D r) (S r) (deriv D r) (deriv S r) r lam γ (deriv φ r) (qPotentialD g (φ r))
      (qOrbitSlope D S r) z w=0 := by
  have d:deriv D r=D r*γ*r*(deriv φ r)^2:=by
    have h:=(div_eq_iff (A.lapse r e).ne').mp (A.logLapse r e);linear_combination h
  rw [residual_conversion (A.radius.trans e).ne' (A.lapse r e).ne' (A.speed r e).ne' en,d,speed_slope A e]
  simp [Complex.ofReal_ne_zero.mpr en,Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',
    Complex.ofReal_ne_zero.mpr (A.speed r e).ne']

#print axioms actual_retained_constraint
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
