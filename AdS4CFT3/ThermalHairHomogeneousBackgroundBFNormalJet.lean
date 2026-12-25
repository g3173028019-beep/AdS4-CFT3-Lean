import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalInputs
import AdS4CFT3.ThermalHairHomogeneousConstraintGeometryRealJets

/-! # Genuine nonlinear BF background normal equation

For the scalar of the background itself let
X=r√r φ, N=r√r(3φ/2+r p), p=φ′.
Its exact nonlinear KG and true light-speed derivative imply
    X′=N/r,
    N′=[A(N−3X/2)+C X]/r,
where A=2−rS′/S and
    C=(9/4)(1−D r²/S)+h(D r²/S)φ².
Both coefficients are genuine background geometry and quartic-force
corrections. Unlike the coupled fluctuation's effective BF mass,
the background KG uses V′ itself rather than the linearized V″ or
a gravitational backreaction term. This gives the strong weighted
normal remainder from the original finite BF data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

def backgroundBFWeight (r:ℝ):ℝ:=r*Real.sqrt r
def backgroundBFValue (φ:ℝ→ℝ) (r:ℝ):ℝ:=backgroundBFWeight r*φ r
def backgroundBFNormal (φ p:ℝ→ℝ) (r:ℝ):ℝ:=backgroundBFWeight r*((3/2)*φ r+r*p r)

def backgroundBFDrift (P:PhysicalWeylProblem) (r:ℝ):ℝ:=
  -(r*P.Z r-2*P.s r)/P.s r+P.g*r^2*(P.p r)^2
def backgroundBFMassCorrection (P:PhysicalWeylProblem) (h:ℝ) (φ:ℝ→ℝ) (r:ℝ):ℝ:=
  (9/4)*(1-P.d r*r^2/P.s r)+h*(P.d r*r^2/P.s r)*(φ r)^2

theorem backgroundBFWeight_radial_jet {r:ℝ} (rp:0<r):
    HasDerivAt backgroundBFWeight ((3/2)*Real.sqrt r) r:=by
  apply ((hasDerivAt_id' r).fun_mul (Real.hasDerivAt_sqrt rp.ne')).congr_deriv
  have sn:(Real.sqrt r)≠0:=(Real.sqrt_pos.mpr rp).ne'
  field_simp [sn]
  nlinarith [Real.sq_sqrt rp.le]

theorem backgroundBFValue_radial_jet {r:ℝ} (rp:0<r)
    {φ p:ℝ→ℝ} (V:HasDerivAt φ (p r) r):
    HasDerivAt (backgroundBFValue φ) (backgroundBFNormal φ p r/r) r:=by
  apply ((backgroundBFWeight_radial_jet rp).fun_mul V).congr_deriv
  unfold backgroundBFNormal backgroundBFWeight
  field_simp [rp.ne'] <;> ring

theorem actual_background_BF_normal_jet
    {P:PhysicalWeylProblem} (G:RealConstraintFirstJets P.R P.g P.d P.s P.Z P.p P.b P.M)
    {φ:ℝ→ℝ} {h r:ℝ} (rp:0<r) (hr:P.R<r) (sn:P.s r≠0)
    (V:HasDerivAt φ (P.p r) r) (force:P.b r=qBFQuarticForce h (φ r)):
    HasDerivAt (backgroundBFNormal φ P.p)
      ((backgroundBFDrift P r*(backgroundBFNormal φ P.p r-(3/2)*backgroundBFValue φ r)+
        backgroundBFMassCorrection P h φ r*backgroundBFValue φ r)/r) r:=by
  have H:=((backgroundBFWeight_radial_jet rp).fun_mul
    ((V.const_mul (3/2:ℝ)).fun_add ((hasDerivAt_id' r).fun_mul (G.gradient r hr))))
  apply H.congr_deriv
  unfold backgroundBFNormal backgroundBFValue backgroundBFWeight backgroundBFDrift backgroundBFMassCorrection
  rw [force]
  unfold qBFQuarticForce
  field_simp [rp.ne',sn]
  ring

#print axioms actual_background_BF_normal_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
