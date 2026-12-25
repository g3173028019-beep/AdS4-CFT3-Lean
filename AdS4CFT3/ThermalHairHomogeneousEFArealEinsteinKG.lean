import AdS4CFT3.ThermalHairHomogeneousEFArealGeometry
import AdS4CFT3.ThermalHairHomogeneousEinsteinKGPolynomials

/-!
# Actual advanced EF angular and Einstein–KG equations

In the actual EF geometry D>0 is sufficient for a nonsingular
inverse at F=0. The fiber connection trace is differentiated
directly. The radial null Einstein equation fixes D_r/D, the
actual mixed orbit Einstein equation fixes F_v, and the angular
equation is the same curvature/potential polynomial, all without
dividing by F. The determinant and inverse give the genuine EF
KG density: temporal flux r² phi_r, radial flux r²(phi_v+D F phi_r).
These true time-dependent rows will be linearized at the actual
finite-hair background.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Finset

def efFiberProducts4 (r:ℝ) (J:EFOrbitJet) (i j:Orbit):ℝ:=
  ∑ c:Coord,∑ e:Coord,
    (efWarpedConnection r J c c e*efWarpedConnection r J e (.inr i) (.inr j)-
    efWarpedConnection r J c (.inr j) e*efWarpedConnection r J e (.inr i) c)

theorem actual_EF_fiber_connection_products (r:ℝ) (rn:r≠0)
    (J:EFOrbitJet) (bn:J.B≠0) (i j:Orbit):
    efFiberProducts4 r J i j=
      (-r*J.dB 0/J.B^2+r*J.A*J.dB 1/J.B^3)*diagonal i j:=by
  fin_cases i <;> fin_cases j <;>
    simp [efFiberProducts4,Fintype.sum_sum_type,Fin.sum_univ_two,efWarpedConnection,
      efOrbitInverse,efOrbitConn,efConnNumerator,efConnDenominator,diagonal] <;>
      field_simp [rn,bn] <;> ring

/-- The extra differentiated angular-block connections are
d_v(-r/B) and d_r(r A/B²); angular intrinsic Ricci is K h in
the chosen intrinsic normal frame. -/
def efFiberDerivative (r:ℝ) (J:EFOrbitJet):ℝ:=
  r*J.dB 0/J.B^2+J.A/J.B^2+r*J.dA 1/J.B^2-2*r*J.A*J.dB 1/J.B^3

def efArealRicciFiber (K r:ℝ) (J:EFOrbitJet) (i j:Orbit):ℝ:=
  (K+efFiberDerivative r J)*diagonal i j+efFiberProducts4 r J i j

theorem actual_EF_DF_fiber_Ricci {K r D F Dr Fr:ℝ}
    (rn:r≠0) (dn:D≠0) (J:EFOrbitJet)
    (a:J.A= -D^2*F) (b:J.B=D)
    (ar:J.dA 1= -2*D*Dr*F-D^2*Fr) (br:J.dB 1=Dr) (i j:Orbit):
    efArealRicciFiber K r J i j=(K-F-r*Fr-r*F*Dr/D)*diagonal i j:=by
  have bn:J.B≠0:=b ▸ dn
  rw [efArealRicciFiber,actual_EF_fiber_connection_products r rn J bn]
  unfold efFiberDerivative
  rw [a,b,ar,br]
  field_simp [dn] <;> ring

def efMomentumPolynomial {𝕜:Type*} [CommRing 𝕜] (r γ D F Fv φv p:𝕜):𝕜:=
  D*Fv+2*γ*r*(φv+D*F*p)*φv

def efDensityPolynomial {𝕜:Type*} [CommRing 𝕜] (r γ D Dr p:𝕜):𝕜:=
  Dr-γ*r*D*p^2

theorem exact_EF_momentum_polynomial_iff {r D:ℝ} (rn:r≠0) (dn:D≠0)
    (γ F Fv φv p:ℝ):
    -Fv/r=2*γ*(φv/D+F*p)*φv↔efMomentumPolynomial r γ D F Fv φv p=0:=by
  unfold efMomentumPolynomial
  constructor
  · intro h
    field_simp [rn,dn] at h
    linear_combination -h
  · intro h
    field_simp [rn,dn]
    linear_combination -h

theorem exact_EF_density_polynomial_iff {r D:ℝ} (rn:r≠0) (dn:D≠0)
    (γ Dr p:ℝ):
    2*Dr/(r*D)=2*γ*p^2↔efDensityPolynomial r γ D Dr p=0:=by
  unfold efDensityPolynomial
  constructor
  · intro h
    field_simp [rn,dn] at h
    linear_combination h
  · intro h
    field_simp [rn,dn]
    linear_combination h

theorem actual_EF_Einstein_polynomial_rows {K r D F Dv Dr Fv Fr:ℝ}
    (rn:r≠0) (dn:D≠0) (J:EFOrbitJet)
    (a:J.A= -D^2*F) (b:J.B=D)
    (av:J.dA 0= -2*D*Dv*F-D^2*Fv) (ar:J.dA 1= -2*D*Dr*F-D^2*Fr)
    (bv:J.dB 0=Dv) (br:J.dB 1=Dr)
    (sa:J.ddA 0 1=J.ddA 1 0) (sb:J.ddB 0 1=J.ddB 1 0)
    (γ φv p U:ℝ):
    (efArealRicciOrbit r J 1 1=2*γ*p^2∧
      efArealRicciOrbit r J 0 0/D+F*efArealRicciOrbit r J 1 0=
        2*γ*(φv/D+F*p)*φv∧
      efArealRicciFiber K r J 0 0=r^2*U)↔
    (efDensityPolynomial r γ D Dr p=0∧
      efMomentumPolynomial r γ D F Fv φv p=0∧
      angularPolynomial K r D F Dr Fr U=0):=by
  obtain ⟨rr,rv⟩:=actual_EF_DF_orbit_Ricci_readouts rn dn J a b av ar bv br sa sb
  have angular:=actual_EF_DF_fiber_Ricci (K:=K) rn dn J a b ar br 0 0
  rw [rr,rv,angular]
  simp only [diagonal,eq_self,ite_true,mul_one]
  rw [exact_EF_density_polynomial_iff rn dn,exact_EF_momentum_polynomial_iff rn dn,exact_angular_polynomial_iff dn]

theorem actual_EF_volume_and_inverse_density {r D F:ℝ} (rp:0<r) (dp:0<D):
    Real.sqrt (D^2*r^2*r^2)=D*r^2∧
    Real.sqrt (D^2*r^2*r^2)*(1/D)=r^2∧
    Real.sqrt (D^2*r^2*r^2)*F=r^2*D*F:=by
  have E:D^2*r^2*r^2=(D*r^2)^2:=by ring
  rw [E,Real.sqrt_sq_eq_abs,abs_of_pos (mul_pos dp (sq_pos_of_pos rp))]
  refine ⟨rfl,?_,?_⟩
  · field_simp [dp.ne']
  · ring

def efTemporalKGFlux {𝕜:Type*} [CommRing 𝕜] (r p:𝕜):𝕜:=r^2*p
def efRadialKGFlux {𝕜:Type*} [CommRing 𝕜] (r D F φv p:𝕜):𝕜:=r^2*(φv+D*F*p)
def efKGResidual {𝕜:Type*} [CommRing 𝕜] (r D b radialDerivative temporalDerivative:𝕜):𝕜:=
  radialDerivative+temporalDerivative-r^2*D*b

#print axioms actual_EF_DF_fiber_Ricci
#print axioms actual_EF_Einstein_polynomial_rows
#print axioms actual_EF_volume_and_inverse_density
end AdS4CFT3.Scalar.Thermal.Homogeneous
