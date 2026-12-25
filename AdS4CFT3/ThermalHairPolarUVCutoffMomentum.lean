import AdS4CFT3.ThermalHairPolarUVMomentumPrimitive
import AdS4CFT3.ThermalHairPolarUVSectionMomentum
import AdS4CFT3.ThermalHairPolarUVInducedMetric

/-!
# Local canonical momentum at the gauge-fixed cutoff

This is the mixed t-i stress, not the radial canonical scalar momentum.
Each separate Brown--York and intrinsic curvature contribution generally
has a linearly divergent piece after the r³ rescaling. The subtraction
is made at the level of the actual metric and its derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

def extrinsicMomentum (D S : ℝ→ℝ) (k : ℝ→ℂ) (r : ℝ) :=
  -(r:ℂ)^2*deriv k r/(2*(radialWeight D S r:ℂ)*((D r:ℂ)*(S r:ℂ)))
def inducedMomentum (D S : ℝ→ℝ) (z : ℂ) (lam : ℝ) (c e k : ℝ→ℂ) (r : ℝ) :=
  Section.momentumCurvature ((D r:ℂ)*(S r:ℂ)) z (c r) (e r) (k r) lam

theorem conformal_factor_jet {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) : HasDerivAt (normRed D S)
    (normRed D S r/(r:ℂ)*((r:ℂ)*(qOrbitSlope D S r:ℂ)/(S r:ℂ)-2)) r := by
  have x:HasDerivAt (fun r : ℝ=>(r:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have rp:=Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'
  have dp:=Complex.ofReal_ne_zero.mpr (A.lapse r e).ne';have sp:=Complex.ofReal_ne_zero.mpr (A.speed r e).ne'
  apply ((((A.lapseSmooth r e).hasDerivAt.ofReal_comp).fun_mul (A.speedSmooth r e).hasDerivAt.ofReal_comp).fun_div
    (x.fun_pow 2) (pow_ne_zero 2 rp)).congr_deriv
  dsimp [normRed,qOrbitSlope];push_cast;field_simp [rp,dp,sp] <;> ring

theorem gauge_shift_jet {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {z m h : ℂ} {ξ J t L : ℝ→ℂ} (G : SurfaceGauge R D S z m h ξ J t L) {r : ℝ} (e : R<r) :
    HasDerivAt (boundaryMixed D S z t L)
      (normRed D S r/(r:ℂ)*((r:ℂ)*(qOrbitSlope D S r:ℂ)/(S r:ℂ)-2)*t r+
      2*(D r:ℂ)*z*ξ r/((S r:ℂ)*(r:ℂ)^2)-(D r:ℂ)*J r/(r:ℂ)^2) r := by
  apply (((conformal_factor_jet A e).fun_mul (G.timeJet r e)).fun_sub ((G.angleJet r e).const_mul z)).congr_deriv
  dsimp [timeDrive,angleDrive,normRed];field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',
    Complex.ofReal_ne_zero.mpr (A.speed r e).ne'] <;> ring

theorem finite_cutoff_momentum {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {z m h : ℂ} {ξ J t L : ℝ→ℂ} (G : SurfaceGauge R D S z m h ξ J t L) {r : ℝ} (e : R<r) :
    (r:ℂ)^3*extrinsicMomentum D S (boundaryMixed D S z t L) r=
      normMixed D S r*((r:ℂ)^2*J r)/2-z*ξ r*normMixed D S r/((S r:ℂ)/(r:ℂ)^2)-
        ((r:ℂ)^2*t r)*((r:ℂ)*((r:ℂ)*(qOrbitSlope D S r:ℂ)/(S r:ℂ)-2))/(2*(r:ℂ)*(radialWeight D S r:ℂ)) := by
  dsimp [extrinsicMomentum];rw [(gauge_shift_jet A G e).deriv]
  dsimp [normMixed,normRed]
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne',
    Complex.ofReal_ne_zero.mpr (A.lapse r e).ne',Complex.ofReal_ne_zero.mpr (radial_weight_jet A e).1.ne'] <;> ring

theorem finite_momentum_subtraction {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {z m h : ℂ} {ξ J t L : ℝ→ℂ} (G : SurfaceGauge R D S z m h ξ J t L) (C : ℝ→ℂ) {r : ℝ} (e : R<r) :
    let c:=boundarySize lam C ξ L;let k:=boundaryMixed D S z t L;let v:=boundaryShape L
    let n:=normRed D S r;let i:=normMixed D S r;let s:=(S r:ℂ)/(r:ℂ)^2;let b:=(r:ℂ)*(qOrbitSlope D S r:ℂ)/(S r:ℂ)
    (r:ℂ)^3*(inducedMomentum D S z lam c v k r-extrinsicMomentum D S k r)=
      (z*((r:ℂ)*(c r-m))+z*(1+(lam:ℂ)/2)*((r:ℂ)*v r)-(r:ℂ)*k r)/n+
      z*m*((r:ℂ)*(1/n-1))-i*((r:ℂ)^2*J r-2*z*(r:ℂ)*m)/2-z*m*((r:ℂ)*(i-1))+
      z*ξ r*i/s+((r:ℂ)^2*t r)*((r:ℂ)*(b-2))/(2*((r:ℂ)*(radialWeight D S r:ℂ))) := by
  dsimp only
  rw [mul_sub,finite_cutoff_momentum A G e]
  dsimp only [inducedMomentum,Section.momentumCurvature,normRed]
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne',
    Complex.ofReal_ne_zero.mpr (A.lapse r e).ne',Complex.ofReal_ne_zero.mpr (radial_weight_jet A e).1.ne'] <;> ring

#print axioms finite_momentum_subtraction
end AdS4CFT3.Scalar.Thermal.Polar.UV
