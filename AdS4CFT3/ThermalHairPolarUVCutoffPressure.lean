import AdS4CFT3.ThermalHairPolarUVBoundaryAnisotropy
import AdS4CFT3.ThermalHairPolarUVWardSource

/-!
# A finite-cutoff pressure equation from the actual Einstein constraints

The pressure here is the explicit derivative of the induced spatial
volume and time lapse plus the intrinsic and scalar counterterms. Its
local Ward equation is proved by the finite-hair background curvature
and the original radial Einstein momentum row, rather than taken as an
input CFT Ward identity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Real Hamilton
open scoped Topology

def canonicalPressure (γ μ : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (lam : ℝ) (p k c u : ℝ→ℂ) (r : ℝ) :=
  (r:ℂ)^3*(Codazzi.pressureGeometry (r:ℂ) ((D r:ℂ)*(S r:ℂ)) (radialWeight D S r:ℂ)
    z lam (p r) (k r) (c r) (deriv p r) (deriv c r)+(matterCounterSlope γ μ φ r:ℂ)*u r)

theorem finite_geometric_Ward {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (er : R<r) (P : DifferentiableAt ℝ φ r) (PP : DifferentiableAt ℝ (deriv φ) r)
    {z m h : ℂ} {H J C V ξ t L : ℝ→ℂ} (K : SliceEquations g γ R lam D S φ z H J C V)
    (X : RadialGauge R D S H ξ h) (G : SurfaceGauge R D S z m h ξ J t L) :
    let p:=boundaryTime D S z H ξ t;let k:=boundaryMixed D S z t L
    let c:=boundarySize lam C ξ L;let e:=boundaryShape L;let u:=gaugeMatterField φ ξ V
    let n:=(D r:ℂ)*(S r:ℂ);let ρ:=(radialWeight D S r:ℂ)
    z*Codazzi.momentumGeometry n ρ r z lam (c r) (e r) (k r) (deriv k r)+
      Codazzi.pressureGeometry r n ρ z lam (p r) (k r) (c r) (deriv p r) (deriv c r)-
      (1+(lam:ℂ)/2)*Codazzi.shearGeometry n ρ r z (p r) (k r) (e r) (deriv e r)-
      (p r)/2*cutoffAnisotropy D S r= -2*(γ:ℂ)*((deriv φ r:ℝ):ℂ)/ρ*u r := by
  let f:ℂ:=timeSlope D S r;let l:ℂ:=(deriv D r/D r:ℝ);let fp:ℂ:=((deriv (timeSlope D S) r:ℝ):ℂ);let v:ℂ:=((deriv φ r:ℝ):ℂ)
  let ρ:ℂ:=radialWeight D S r
  have rn:=Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne'
  have dn:=Complex.ofReal_ne_zero.mpr (A.lapse r er).ne';have sn:=Complex.ofReal_ne_zero.mpr (A.speed r er).ne'
  have wn:=Complex.ofReal_ne_zero.mpr (radial_weight_jet A er).1.ne'
  have ld:l=(γ:ℂ)*(r:ℂ)*v^2:=by dsimp [l,v];exact_mod_cast A.logLapse r er
  have geom:fp=2*((D r:ℂ)+(S r:ℂ))/((r:ℂ)^2*(S r:ℂ))-2*(γ:ℂ)*v^2-f*(f-l):=by
    dsimp only [fp,v,f,l];exact_mod_cast (time_slope_jet A er P PP).deriv
  have ws:(weightSlope D S r:ℂ)=l-f/2:=by
    dsimp [l,f,weightSlope,timeSlope,qOrbitSlope];push_cast;field_simp [dn,sn] <;> ring
  have rad:deriv ξ r=H r/2-(l-f/2)*ξ r:=by rw [(X.jet r er).deriv,ws]
  have time:= (G.timeJet r er).deriv;have ang:=(G.angleJet r er).deriv
  have s:=Codazzi.extrinsic_spatial_Ward rn dn sn wn z (lam:ℂ) (γ:ℂ) v l f fp (H r) (J r) (C r) (V r) (deriv C r) (deriv H r)
    (ξ r) (t r) (L r) (deriv ξ r) (deriv t r) (deriv L r) ld geom (true_lapse_fluctuation_jet A K er) rad time ang
  have EqF:(qOrbitSlope D S r:ℂ)/(S r:ℂ)=f:=by dsimp [f,timeSlope];push_cast;rfl
  have kp:deriv (boundaryMixed D S z t L) r=((D r:ℂ)*(S r:ℂ)/(r:ℂ)^2)*(f-2/(r:ℂ))*t r+
      ((D r:ℂ)*(S r:ℂ)/(r:ℂ)^2)*deriv t r-z*deriv L r:=by
    rw [(gauge_shift_jet A G er).deriv,time,ang]
    dsimp [normRed,timeDrive,angleDrive,f,timeSlope];push_cast
    field_simp [rn,sn] <;> ring
  have ep:deriv (boundaryShape L) r= -deriv L r:=(G.angleJet r er).differentiableAt.hasDerivAt.neg.deriv
  dsimp only
  rw [induced_time_jet A er P PP G X (K.smoothH r er),induced_size_jet G X er (A.radius.trans er).ne' (K.smoothC r er),kp,ep]
  dsimp only [boundaryTime,boundaryMixed,boundarySize,boundaryShape,gaugeMatterField,matterLie,cutoffAnisotropy]
  rw [EqF];exact s

theorem finite_pressure_counterterm {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (er : R<r) (P : DifferentiableAt ℝ φ r) (PP : DifferentiableAt ℝ (deriv φ) r)
    {z m h : ℂ} {H J C V ξ t L : ℝ→ℂ} (K : SliceEquations g γ R lam D S φ z H J C V)
    (X : RadialGauge R D S H ξ h) (G : SurfaceGauge R D S z m h ξ J t L) (μ : ℝ) :
    let p:=boundaryTime D S z H ξ t;let k:=boundaryMixed D S z t L
    let c:=boundarySize lam C ξ L;let u:=gaugeMatterField φ ξ V
    canonicalPressure γ μ D S φ z lam p k c u r=
      (1+(lam:ℂ)/2)*canonicalAngular D S z H ξ t L r-z*canonicalMomentum D S z lam C ξ t L r+
      ((r:ℂ)*p r)*((r:ℂ)^2*cutoffAnisotropy D S r)/2+scalarWardSource γ μ D S φ u r := by
  have W:=finite_geometric_Ward A er P PP K X G
  have ct:=Codazzi.add_matter_counter W (matterCounterSlope γ μ φ r:ℂ)
  dsimp only at ct ⊢
  dsimp only [Codazzi.momentumGeometry,Codazzi.shearGeometry] at ct
  rw [Section.outside_momentum_derivative] at ct
  dsimp only [canonicalPressure,canonicalAngular,canonicalMomentum,inducedMomentum,extrinsicMomentum,
    curvatureStress,extrinsicStress,scalarWardSource]
  linear_combination (norm:=ring) (r:ℂ)^3*ct

#print axioms finite_geometric_Ward
#print axioms finite_pressure_counterterm
end AdS4CFT3.Scalar.Thermal.Polar.UV
