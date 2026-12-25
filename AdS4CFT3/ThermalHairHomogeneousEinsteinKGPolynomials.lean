import AdS4CFT3.ThermalHairHomogeneousTimeDependentArealGeometry
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt

/-!
# Actual homogeneous time-dependent Einstein–KG rows in polynomial form

For the diagonal areal metric A=D²F, B=F⁻¹ and scalar phi(t,r),
the trace-reversed Einstein equation has scalar derivative coefficient
2 gamma and common potential U(phi)=-3+2 gamma V(phi). The mixed
time/radial equation, orbit difference and angular Einstein equation
are equivalent to the three explicitly displayed polynomial rows.
The scalar KG volume and time/radial density weights are derived from
the same full four-dimensional determinant and inverse metric. No
perturbative harmonic projection, and in particular no division by
the compact angular eigenvalue, occurs.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous

/-- The homogeneous radial momentum Einstein residual. -/
def momentumPolynomial {𝕜:Type*} [CommRing 𝕜] (r γ F Ft φt p:𝕜):𝕜:=
  Ft+2*γ*r*F*φt*p

/-- The homogeneous orbit difference Einstein residual, with the
nonzero denominators D,F cleared. The time kinetic term remains. -/
def densityPolynomial {𝕜:Type*} [CommRing 𝕜] (r γ D F Dr φt p:𝕜):𝕜:=
  D*F^2*Dr-γ*r*(D^2*F^2*p^2+φt^2)

/-- Trace-reversed angular Einstein residual. K=-1 for a compact
hyperbolic unit-curvature surface. U includes cosmological constant. -/
def angularPolynomial {𝕜:Type*} [CommRing 𝕜] (K r D F Dr Fr U:𝕜):𝕜:=
  D*(K-F-r*Fr-r^2*U)-r*F*Dr

theorem exact_momentum_polynomial_iff {r F:ℝ} (rn:r≠0) (fn:F≠0)
    (γ Ft φt p:ℝ):
    -Ft/(r*F)=2*γ*φt*p↔momentumPolynomial r γ F Ft φt p=0:=by
  unfold momentumPolynomial
  constructor
  · intro h
    field_simp [rn,fn] at h
    linear_combination -h
  · intro h
    field_simp [rn,fn]
    linear_combination -h

theorem exact_density_polynomial_iff {r D F:ℝ} (rn:r≠0) (dn:D≠0) (fn:F≠0)
    (γ Dr φt p:ℝ):
    2*F*Dr/(r*D)=2*γ*(F*p^2+φt^2/(D^2*F))↔
       densityPolynomial r γ D F Dr φt p=0:=by
  unfold densityPolynomial
  constructor
  · intro h
    field_simp [rn,dn,fn] at h
    linear_combination h
  · intro h
    field_simp [rn,dn,fn]
    linear_combination h

theorem exact_angular_polynomial_iff {D:ℝ} (dn:D≠0) (K r F Dr Fr U:ℝ):
    K-F-r*Fr-r*F*Dr/D=r^2*U↔angularPolynomial K r D F Dr Fr U=0:=by
  unfold angularPolynomial
  constructor
  · intro h
    field_simp [dn] at h
    linear_combination h
  · intro h
    field_simp [dn]
    linear_combination h

/-- The exact Einstein tr, base-trace difference, and angular components
of the actual areal 4D geometry are equivalent to the polynomial
system. The scalar potential enters the angular equation only because
it cancels from the other two trace-reversed rows. -/
theorem actual_homogeneous_Einstein_polynomial_rows {K r D F Dt Dr Ft Fr:ℝ}
    (rn:r≠0) (dn:D≠0) (fn:F≠0)
    (J:OrbitMetricJet)
    (a:J.A=D^2*F) (b:J.B=F⁻¹)
    (a_t:J.dA 0=2*D*Dt*F+D^2*Ft) (ar:J.dA 1=2*D*Dr*F+D^2*Fr)
    (bt:J.dB 0= -Ft/F^2) (br:J.dB 1= -Fr/F^2)
    (sa:J.ddA 0 1=J.ddA 1 0) (sb:J.ddB 0 1=J.ddB 1 0)
    (γ φt p U:ℝ):
    (arealRicciOrbit r J 0 1=2*γ*φt*p ∧
      arealRicciOrbit r J 1 1/J.B+arealRicciOrbit r J 0 0/J.A=
        2*γ*(F*p^2+φt^2/(D^2*F)) ∧
      arealRicciFiber K r J 0 0=r^2*U)↔
    (momentumPolynomial r γ F Ft φt p=0 ∧ densityPolynomial r γ D F Dr φt p=0 ∧
      angularPolynomial K r D F Dr Fr U=0):=by
  obtain ⟨tr,diag⟩:=actual_areal_DF_ricci_readouts rn dn fn J a b a_t ar bt br sa sb
  have fiber:=actual_areal_DF_fiber_readout (K:=K) rn dn fn J a b ar br 0 0
  rw [tr,diag,fiber]
  simp only [diagonal,eq_self,ite_true,mul_one]
  rw [exact_momentum_polynomial_iff rn fn,exact_density_polynomial_iff rn dn fn,
    exact_angular_polynomial_iff dn]

/-- Absolute metric volume in an intrinsic angular normal frame,
computed from diag(-D²F, 1/F, r², r²). -/
theorem actual_areal_volume {r D F:ℝ} (rp:0<r) (dp:0<D) (fp:0<F):
    Real.sqrt ((D^2*F)*F⁻¹*r^2*r^2)=D*r^2:=by
  have E:(D^2*F)*F⁻¹*r^2*r^2=(D*r^2)^2:=by
    field_simp [fp.ne'] <;> ring
  rw [E,Real.sqrt_sq_eq_abs,abs_of_pos (mul_pos dp (sq_pos_of_pos rp))]

theorem actual_areal_KG_density_weights {r D F:ℝ} (rp:0<r) (dp:0<D) (fp:0<F):
    Real.sqrt ((D^2*F)*F⁻¹*r^2*r^2)*(-(D^2*F)⁻¹)= -r^2/(D*F) ∧
    Real.sqrt ((D^2*F)*F⁻¹*r^2*r^2)*F=r^2*(D*F):=by
  rw [actual_areal_volume rp dp fp]
  constructor <;> field_simp [dp.ne',fp.ne'] <;> ring

def radialKGFlux (r D F p:ℝ):ℝ:=r^2*D*F*p
def temporalKGFlux (r D F φt:ℝ):ℝ:=r^2/(D*F)*φt
def homogeneousKGResidual (r D b radialDerivative temporalDerivative:ℝ):ℝ:=
  radialDerivative-temporalDerivative-r^2*D*b

/-- Quartic BF potential in the existing AdS4 thermal conventions,
with the normalized cosmological term in the trace-reversed Einstein
equation. Its derivative is the previously used quarticPrime, and
dU/dphi=2 gamma V'(phi). -/
def homogeneousQuarticPotential (g φ:ℝ):ℝ:= -(9/8)*φ^2+g*φ^4/4
def homogeneousQuarticForce (g φ:ℝ):ℝ:= -(9/4)*φ+g*φ^3
def homogeneousQuarticMass (g φ:ℝ):ℝ:= -(9/4)+3*g*φ^2
def homogeneousRicciPotential (g γ φ:ℝ):ℝ:= -3+2*γ*homogeneousQuarticPotential g φ

theorem homogeneous_quartic_force_jet (g φ:ℝ):
    HasDerivAt (homogeneousQuarticPotential g) (homogeneousQuarticForce g φ) φ:=by
  unfold homogeneousQuarticPotential homogeneousQuarticForce
  convert (((hasDerivAt_id' φ).fun_pow 2).const_mul (-(9/8):ℝ)).add
    ((((hasDerivAt_id' φ).fun_pow 4).const_mul g).div_const 4) using 1 <;> ring

theorem homogeneous_quartic_mass_jet (g φ:ℝ):
    HasDerivAt (homogeneousQuarticForce g) (homogeneousQuarticMass g φ) φ:=by
  unfold homogeneousQuarticForce homogeneousQuarticMass
  convert ((hasDerivAt_id' φ).const_mul (-(9/4):ℝ)).add
    (((hasDerivAt_id' φ).fun_pow 3).const_mul g) using 1 <;> ring

theorem homogeneous_Ricci_potential_jet (g γ φ:ℝ):
    HasDerivAt (homogeneousRicciPotential g γ) (2*γ*homogeneousQuarticForce g φ) φ:=by
  unfold homogeneousRicciPotential
  exact ((homogeneous_quartic_force_jet g φ).const_mul (2*γ)).const_add (-3)

#print axioms actual_homogeneous_Einstein_polynomial_rows
#print axioms actual_areal_KG_density_weights
#print axioms homogeneous_Ricci_potential_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
