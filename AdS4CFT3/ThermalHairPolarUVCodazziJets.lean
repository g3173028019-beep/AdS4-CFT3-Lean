import AdS4CFT3.ThermalHairPolarUVMomentumReadout

/-!
# Actual geometry and gauge jets for the spatial cutoff pressure

The radial derivative of f=(DS)′/(DS) follows from the old finite-hair
orbit curvature and angular balance. The H derivative is the physical
four-dimensional Einstein momentum constraint. They are used at every
finite radius, not asymptotic assumptions for a stress tensor.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Real Hamilton
open scoped Topology

def timeSlope (D S : ℝ→ℝ) (r : ℝ) := qOrbitSlope D S r/S r

theorem time_slope_jet {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (P : DifferentiableAt ℝ φ r) (PP : DifferentiableAt ℝ (deriv φ) r) :
    let f:=timeSlope D S r;let l:=deriv D r/D r
    HasDerivAt (timeSlope D S) (2*(D r+S r)/(r^2*S r)-2*γ*(deriv φ r)^2-f*(f-l)) r := by
  let l:=deriv D r/D r
  have rp:=(A.radius.trans e).ne';have dp:=(A.lapse r e).ne';have sp:=(A.speed r e).ne'
  have b:D r*qPolarMultiplier g γ φ r=(-D r-S r-r*deriv S r)/r^2:=by
    apply (eq_div_iff (pow_ne_zero 2 rp)).mpr;linear_combination A.angular r e
  have Z:=qOrbit_slope_jet A e P PP
  apply (Z.fun_div (A.speedSmooth r e).hasDerivAt sp).congr_deriv
  simp only [timeSlope,qOrbitSlope,A.logLapse r e]
  have V:-2*D r*qPolarMultiplier g γ φ r= -2*((-D r-S r-r*deriv S r)/r^2):=by linear_combination (-2)*b
  rw [V];field_simp [rp,sp] <;> ring

theorem true_lapse_fluctuation_jet {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {z : ℂ} {H J C V : ℝ→ℂ} (K : SliceEquations g γ R lam D S φ z H J C V) {r : ℝ} (e : R<r) :
    deriv H r=z*J r/(S r:ℂ)+2*deriv C r+4*(γ:ℂ)*((deriv φ r:ℝ):ℂ)*V r-(timeSlope D S r:ℂ)*H r := by
  have actual:=K.momentum.radial r e
  have product:=density_amplitude_jet (H:=H) (A.lapseSmooth r e).hasDerivAt (A.speedSmooth r e).hasDerivAt (K.smoothH r e).hasDerivAt
  have eq:=product.unique actual
  dsimp [densitySlope] at eq;dsimp [timeSlope,qOrbitSlope];push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (A.lapse r e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne']
  linear_combination eq

theorem induced_time_jet {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (P : DifferentiableAt ℝ φ r) (PP : DifferentiableAt ℝ (deriv φ) r)
    {z m h : ℂ} {H J ξ t L : ℝ→ℂ} (G : SurfaceGauge R D S z m h ξ J t L) (X : RadialGauge R D S H ξ h)
    (hH : DifferentiableAt ℝ H r) :
    deriv (boundaryTime D S z H ξ t) r=
      deriv H r+((deriv (timeSlope D S) r:ℝ):ℂ)*ξ r+(timeSlope D S r:ℂ)*deriv ξ r+2*z*deriv t r := by
  have s:=(time_slope_jet A e P PP).differentiableAt.hasDerivAt.ofReal_comp
  have a:=(hH.hasDerivAt.fun_add (s.fun_mul (X.jet r e).differentiableAt.hasDerivAt)).fun_add ((G.timeJet r e).differentiableAt.hasDerivAt.const_mul (2*z))
  have q (u : ℝ) : (timeSlope D S u:ℂ)=(qOrbitSlope D S u:ℂ)/(S u:ℂ):=by simp [timeSlope]
  have eq:boundaryTime D S z H ξ t=fun u=>H u+(timeSlope D S u:ℂ)*ξ u+2*z*t u:=by funext u;rw [q];rfl
  rw [eq,a.deriv];ring

theorem induced_size_jet {R lam : ℝ} {D S : ℝ→ℝ} {z m h : ℂ} {H J C ξ t L : ℝ→ℂ}
    (G : SurfaceGauge R D S z m h ξ J t L) (X : RadialGauge R D S H ξ h)
    {r : ℝ} (e : R<r) (rp : r≠0) (c : DifferentiableAt ℝ C r) :
    deriv (boundarySize lam C ξ L) r=deriv C r-deriv ξ r/(r:ℂ)+ξ r/(r:ℂ)^2+(lam:ℂ)*deriv L r/2 := by
  have x:HasDerivAt (fun r : ℝ=>(r:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have a:=(c.hasDerivAt.fun_sub ((X.jet r e).differentiableAt.hasDerivAt.fun_div x (Complex.ofReal_ne_zero.mpr rp))).fun_add
    (((G.angleJet r e).differentiableAt.hasDerivAt.const_mul (lam:ℂ)).div_const 2)
  change deriv (fun u=>C u-ξ u/(u:ℂ)+(lam:ℂ)*L u/2) r=_
  rw [a.deriv];field_simp [Complex.ofReal_ne_zero.mpr rp] <;> ring

#print axioms time_slope_jet
#print axioms true_lapse_fluctuation_jet
end AdS4CFT3.Scalar.Thermal.Polar.UV
