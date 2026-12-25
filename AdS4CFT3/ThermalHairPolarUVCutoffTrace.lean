import AdS4CFT3.ThermalHairPolarUVHamiltonianTrace
import AdS4CFT3.ThermalHairPolarUVTraceContact

/-!
# Exact physical Hamiltonian trace identity before taking the AdS limit
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton
open scoped Topology

theorem physical_radial_trace {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (er : R<r) (Z : 0<qOrbitSlope D S r) (P : DifferentiableAt ℝ φ r) (PP : DifferentiableAt ℝ (deriv φ) r)
    {z m h : ℂ} {H J C V ξ t L : ℝ→ℂ} (K : SliceEquations g γ R lam D S φ z H J C V)
    (X : RadialGauge R D S H ξ h) (G : SurfaceGauge R D S z m h ξ J t L) :
    let p:=boundaryTime D S z H ξ t;let k:=boundaryMixed D S z t L
    let c:=boundarySize lam C ξ L;let e:=boundaryShape L;let u:=gaugeMatterField φ ξ V
    let f:=(timeSlope D S r:ℂ);let d:=(D r:ℂ);let s:=(S r:ℂ);let x:=(r:ℂ)
    (s/d)*(-deriv p r/x+(f+2/x)*deriv c r)-traceCurvature d s x z lam (p r) (k r) (c r) (e r)=
      2*(γ:ℂ)*((s/d)*((deriv φ r:ℝ):ℂ)*deriv u r-(qPotentialD g (φ r):ℂ)*u r) := by
  let f:ℂ:=timeSlope D S r;let l:ℂ:=(deriv D r/D r:ℝ);let fp:ℂ:=((deriv (timeSlope D S) r:ℝ):ℂ)
  let v:ℂ:=((deriv φ r:ℝ):ℂ);let vp:ℂ:=((deriv (deriv φ) r:ℝ):ℂ);let b:ℂ:=qPotentialD g (φ r)
  have rn:=Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne';have sn:=Complex.ofReal_ne_zero.mpr (A.speed r er).ne'
  have dn:=Complex.ofReal_ne_zero.mpr (A.lapse r er).ne'
  have ld:l=(γ:ℂ)*(r:ℂ)*v^2:=by dsimp [l,v];exact_mod_cast A.logLapse r er
  have geom:fp=2*((D r:ℂ)+(S r:ℂ))/((r:ℂ)^2*(S r:ℂ))-2*(γ:ℂ)*v^2-f*(f-l):=by
    dsimp only [fp,v,f,l];exact_mod_cast (time_slope_jet A er P PP).deriv
  have kg:vp=(D r:ℂ)*b/(S r:ℂ)-(2/(r:ℂ)+f-l)*v:=by
    dsimp only [vp,b,f,l,v];exact_mod_cast scalar_second_jet A er PP
  have ws:(weightSlope D S r:ℂ)=l-f/2:=by
    dsimp [l,f,weightSlope,timeSlope,qOrbitSlope];push_cast;field_simp [dn,sn] <;> ring
  have rad:deriv ξ r=H r/2-(l-f/2)*ξ r:=by rw [(X.jet r er).deriv,ws]
  have T:=radial_trace_algebra rn dn sn z (lam:ℂ) (γ:ℂ) v b l f fp vp (H r) (J r) (C r) (V r)
    (deriv C r) (deriv H r) (deriv V r) (ξ r) (t r) (L r) (deriv ξ r) (deriv t r) (deriv L r)
    ld geom kg (true_lapse_fluctuation_jet A K er) rad (G.timeJet r er).deriv (G.angleJet r er).deriv
  have hrow:=(actual_hamiltonian_elimination A er Z (K.secondC r er) (K.angular r er)).mp (K.diagonal r er)
  have ofZ:((S r:ℂ)*f)=(qOrbitSlope D S r:ℂ):=by dsimp [f,timeSlope];push_cast;field_simp [sn]
  have eq:((S r:ℂ)*f)*deriv C r=traceSource (D r) (S r) r lam γ v b l z (H r) (J r) (C r) (V r) (deriv V r):=by
    rw [ofZ,hrow]
    dsimp [traceSource,hamiltonianSource,v,b,l];push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Z.ne',dn,rn,sn] <;> ring
  dsimp only at T ⊢;rw [eq,sub_self,zero_div] at T
  have eqf:(qOrbitSlope D S r:ℂ)/(S r:ℂ)=f:=by simp [f,timeSlope]
  rw [induced_time_jet A er P PP G X (K.smoothH r er),induced_size_jet G X er (A.radius.trans er).ne' (K.smoothC r er),
    matter_field_jet er PP X (K.smoothV r er)]
  dsimp only [boundaryTime,boundaryMixed,boundarySize,boundaryShape,gaugeMatterField,matterLie]
  rw [eqf];exact sub_eq_zero.mp T

def cutoffKs (D S : ℝ→ℝ) (r : ℝ) := ((r:ℂ)*(radialWeight D S r:ℂ))⁻¹
def cutoffKt (D S : ℝ→ℝ) (r : ℝ) := (timeSlope D S r:ℂ)/(2*(radialWeight D S r:ℂ))
def timeExtrinsic (D S : ℝ→ℝ) (p : ℝ→ℂ) (r : ℝ) := -deriv p r/(2*(radialWeight D S r:ℂ))
def sizeExtrinsic (D S : ℝ→ℝ) (c : ℝ→ℂ) (r : ℝ) := deriv c r/(radialWeight D S r:ℂ)

theorem cutoff_trace_identity {g γ R μ lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (er : R<r) (Z : 0<qOrbitSlope D S r) (P : DifferentiableAt ℝ φ r) (PP : DifferentiableAt ℝ (deriv φ) r)
    {z m h : ℂ} {H J C V ξ t L : ℝ→ℂ} (K : SliceEquations g γ R lam D S φ z H J C V)
    (X : RadialGauge R D S H ξ h) (G : SurfaceGauge R D S z m h ξ J t L) :
    let p:=boundaryTime D S z H ξ t;let k:=boundaryMixed D S z t L
    let c:=boundarySize lam C ξ L;let e:=boundaryShape L;let u:=gaugeMatterField φ ξ V;
    -canonicalEnergy γ μ D S φ lam c e u r+2*canonicalPressure γ μ D S φ z lam p k c u r-traceMatter g γ μ D S φ u r=
      ((r:ℂ)^2*(2-2*cutoffKs D S r))*((r:ℂ)*timeExtrinsic D S p r)+
      ((r:ℂ)^2*(2*(2-cutoffKt D S r-cutoffKs D S r)))*((r:ℂ)*sizeExtrinsic D S c r) := by
  have w:=radial_weight_jet A er
  have w2:(S r:ℂ)/(D r:ℂ)=1/(radialWeight D S r:ℂ)^2:=by
    push_cast;rw [←Complex.ofReal_pow,w.2.1];push_cast;field_simp [(A.lapse r er).ne',(A.speed r er).ne']
  have T:=physical_radial_trace A er Z P PP K X G
  dsimp only at T ⊢
  dsimp only [canonicalPressure,canonicalEnergy,energyGeometry,Codazzi.pressureGeometry,traceMatter,
    cutoffKt,cutoffKs,timeExtrinsic,sizeExtrinsic]
  rw [←T];dsimp only [traceCurvature]
  rw [w2]
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne',Complex.ofReal_ne_zero.mpr w.1.ne',
    Complex.ofReal_ne_zero.mpr (A.lapse r er).ne',Complex.ofReal_ne_zero.mpr (A.speed r er).ne'] <;> ring

#print axioms physical_radial_trace
#print axioms cutoff_trace_identity
end AdS4CFT3.Scalar.Thermal.Polar.UV

