import AdS4CFT3.ThermalHairPolarOrbitCurvature
import AdS4CFT3.ThermalHairPolarAdjointCurrent

/-!
# The finite-hair background jets needed by even constraint transport

Only radial EKG identities from the original branch are used. The expressions
for Z′ and φ″ eliminate both the curvature multiplier and second derivatives
of the background. They are regular at all open exterior points and involve
no spectral divisions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton

structure BackJet (g γ : ℝ) (D S φ : ℝ→ℝ) (r : ℝ) : Prop where
  lapse : HasDerivAt (fun x=>(D x:ℂ)) (dLapse r (D r) (deriv φ r : ℝ) γ) r
  speed : HasDerivAt (fun x=>(S x:ℂ)) (dSpeed r (S r) (qOrbitSlope D S r) (deriv φ r : ℝ) γ) r
  redshift : HasDerivAt (fun x=>(qOrbitSlope D S x:ℂ))
    (dRedshift r (D r) (S r) (deriv φ r : ℝ) γ) r
  scalar : HasDerivAt (fun x=>((deriv φ x:ℝ):ℂ))
    (dProfile r (D r) (S r) (qOrbitSlope D S r) (deriv φ r : ℝ) (qPotentialD g (φ r)) γ) r
  potential : HasDerivAt (fun x=>(qPotentialD g (φ x):ℂ)) ((profileMass g (φ r):ℂ)*((deriv φ r:ℝ):ℂ)) r

theorem actual_background_jet {g γ R : ℝ} {D S φ : ℝ→ℝ}
    (A : QPolarBackData g γ R D S φ) {r : ℝ} (e : R<r)
    (P : DifferentiableAt ℝ φ r) (PP : DifferentiableAt ℝ (deriv φ) r) : BackJet g γ D S φ r := by
  have rn:=(A.radius.trans e).ne';have sn:=(A.speed r e).ne';have dn:=(A.lapse r e).ne'
  have d:deriv D r=D r*γ*r*(deriv φ r : ℝ)^2:=by
    have b:=(div_eq_iff dn).mp (A.logLapse r e);linear_combination b
  have s:deriv S r=qOrbitSlope D S r-γ*r*(deriv φ r : ℝ)^2*S r:=by
    unfold qOrbitSlope;rw [A.logLapse r e];ring
  have t:(-2*D r*qPolarMultiplier g γ φ r-2*qOrbitSlope D S r/r)=
      2*(D r+S r)/r^2-2*γ*(deriv φ r : ℝ)^2*S r:=by
    unfold qOrbitSlope;rw [A.logLapse r e]
    have b:=A.angular r e
    linear_combination (norm:=field_simp [rn] <;> ring) -2*b/r^2
  have j:=((((hasDerivAt_id' r).fun_pow 2).fun_mul (A.speedSmooth r e).hasDerivAt).fun_mul PP.hasDerivAt).unique (A.kg r e)
  simp only [id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one] at j
  have p:deriv (deriv φ) r=D r*qPotentialD g (φ r)/S r-2*deriv φ r/r-
      qOrbitSlope D S r*deriv φ r/S r+γ*r*(deriv φ r : ℝ)^3:=by
    unfold qOrbitSlope;rw [A.logLapse r e]
    linear_combination (norm:=field_simp [rn,sn] <;> ring) j/(r^2*S r)
  constructor
  · apply (A.lapseSmooth r e).hasDerivAt.ofReal_comp.congr_deriv
    rw [d];push_cast;rfl
  · apply (A.speedSmooth r e).hasDerivAt.ofReal_comp.congr_deriv
    rw [s];push_cast;rfl
  · apply (qOrbit_slope_jet A e P PP).ofReal_comp.congr_deriv
    rw [t];push_cast;rfl
  · apply PP.hasDerivAt.ofReal_comp.congr_deriv
    rw [p];push_cast;rfl
  · apply ((actual_potential_mass g (φ r)).comp r P.hasDerivAt).ofReal_comp.congr_deriv
    push_cast;rfl

#print axioms actual_background_jet
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
