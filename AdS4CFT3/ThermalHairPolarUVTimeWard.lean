import AdS4CFT3.ThermalHairPolarUVCutoffPressure

/-!
# Time Codazzi constraint for the actual cutoff energy

The mixed stress is symmetric only after lowering its first index.
Consequently the spatial energy flux contains the factor DS/r² and a
background-anisotropy times the boundary shift. Keeping these two terms
gives the correct enthalpy contact in the boundary energy response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

def energyGeometry (r rho lam c e cp : ℂ) :=
  -2*cp/rho+(lam+2)*(c+lam*e/2)/r^2

theorem temporal_Ward_algebra {r d s rho : ℂ} (rn : r≠0) (dn : d≠0) (sn : s≠0) (wn : rho≠0)
    (z lam γ slope f H J C V Cp ξ t L : ℂ) :
    let dl:=γ*r*slope^2;let n:=d*s
    let ξp:=H/2-(dl-f/2)*ξ;let tp:=z*ξ/s^2-J/s;let Lp:= -d*ξ/(s*r^2)
    let c:=C-ξ/r+lam*L/2;let cp:=Cp-ξp/r+ξ/r^2+lam*Lp/2
    let k:=n/r^2*t-z*L;let kp:=n/r^2*(f-2/r)*t+n/r^2*tp-z*Lp;let e:= -L;
    -z*energyGeometry r rho lam c e cp+lam*(n/r^2)*Codazzi.momentumGeometry n rho r z lam c e k kp-
      (lam*k+2*z*c)*Codazzi.backgroundDifference f rho r+2*γ*z*slope/rho*(V-slope*ξ)=
      -(lam*d*J/(2*r^2)+z*(H/r-2*Cp+(f-2/r)*C-2*γ*slope*V))/rho := by
  dsimp only
  unfold energyGeometry Codazzi.momentumGeometry Codazzi.backgroundDifference Section.momentumCurvature
  rw [Section.outside_momentum_derivative];field_simp [rn,dn,sn,wn] <;> ring

/-- −δTᵗₜ (rather than δTᵗₜ). The intrinsic term is half the actual
spatial scalar curvature variation: δR₂=2(λ+2)(c+λe/2)/r². -/
def canonicalEnergy (γ μ : ℝ) (D S φ : ℝ→ℝ) (lam : ℝ) (c e u : ℝ→ℂ) (r : ℝ) :=
  (r:ℂ)^3*(energyGeometry (r:ℂ) (radialWeight D S r:ℂ) lam (c r) (e r) (deriv c r)-
    (matterCounterSlope γ μ φ r:ℂ)*u r)

theorem finite_energy_constraint {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (er : R<r) {z m h : ℂ} {H J C V ξ t L : ℝ→ℂ} (K : SliceEquations g γ R lam D S φ z H J C V)
    (X : RadialGauge R D S H ξ h) (G : SurfaceGauge R D S z m h ξ J t L) (μ : ℝ) :
    let c:=boundarySize lam C ξ L;let e:=boundaryShape L;let k:=boundaryMixed D S z t L;let u:=gaugeMatterField φ ξ V
    z*canonicalEnergy γ μ D S φ lam c e u r=
      (lam:ℂ)*normRed D S r*canonicalMomentum D S z lam C ξ t L r-
      ((lam:ℂ)*k r+2*z*c r)*((r:ℂ)^3*cutoffAnisotropy D S r)-z*scalarWardSource γ μ D S φ u r := by
  let f:ℂ:=timeSlope D S r;let v:ℂ:=((deriv φ r:ℝ):ℂ)
  have rn:=Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne';have sn:=Complex.ofReal_ne_zero.mpr (A.speed r er).ne'
  have dn:=Complex.ofReal_ne_zero.mpr (A.lapse r er).ne';have wn:=Complex.ofReal_ne_zero.mpr (radial_weight_jet A er).1.ne'
  have ws:(weightSlope D S r:ℂ)=(γ:ℂ)*(r:ℂ)*v^2-f/2:=by
    dsimp [v,f,weightSlope,timeSlope,qOrbitSlope];rw [A.logLapse r er];push_cast;field_simp [sn] <;> ring
  have red:2*(orbitAlpha (D r) (S r) (deriv D r) (deriv S r):ℂ)=f:=by
    dsimp [f,timeSlope,qOrbitSlope,orbitAlpha];push_cast;field_simp [dn,sn] <;> ring
  have off:=K.mixed r er
  dsimp only [offDiagonalConstraint] at off
  rw [red] at off
  have Q:=temporal_Ward_algebra rn dn sn wn z (lam:ℂ) (γ:ℂ) v f (H r) (J r) (C r) (V r) (deriv C r) (ξ r) (t r) (L r)
  dsimp only at Q
  rw [show ((lam:ℂ)*(D r:ℂ)*J r/(2*(r:ℂ)^2)+z*(H r/(r:ℂ)-2*deriv C r+(f-2/(r:ℂ))*C r-2*(γ:ℂ)*v*V r))=0 from off] at Q
  simp only [neg_zero,zero_div] at Q
  have hp:=induced_size_jet (lam:=lam) G X er (A.radius.trans er).ne' (K.smoothC r er)
  rw [(X.jet r er).deriv,ws,(G.angleJet r er).deriv] at hp
  have kp:deriv (boundaryMixed D S z t L) r=((D r:ℂ)*(S r:ℂ)/(r:ℂ)^2)*(f-2/(r:ℂ))*t r+
      ((D r:ℂ)*(S r:ℂ)/(r:ℂ)^2)*timeDrive S z ξ J r-z*angleDrive D S ξ r:=by
    rw [(gauge_shift_jet A G er).deriv];dsimp [normRed,timeDrive,angleDrive,f,timeSlope];push_cast;field_simp [rn,sn] <;> ring
  dsimp only at hp ⊢
  dsimp only [canonicalEnergy,canonicalMomentum,normRed,cutoffAnisotropy,scalarWardSource,inducedMomentum,extrinsicMomentum]
  rw [hp,kp];dsimp only [boundaryShape,boundaryMixed,boundarySize,matterLie,gaugeMatterField,timeDrive,angleDrive]
  dsimp only [Codazzi.momentumGeometry] at Q;rw [Section.outside_momentum_derivative] at Q
  linear_combination (norm:=ring) -(r:ℂ)^3*Q

#print axioms finite_energy_constraint
end AdS4CFT3.Scalar.Thermal.Polar.UV
