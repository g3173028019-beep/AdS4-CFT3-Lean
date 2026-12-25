import AdS4CFT3.ThermalHairPolarStaticEnergyCriterion
import AdS4CFT3.ThermalHairPolarStaticCurrentConservation

/-!
# The curvature-adapted gravitational and BF scalar deformations

A nonobvious but exact choice of diagonal momentum shifts is
  a=-D S(λ+2)/(2Z), b=3γ r S.
The original apparent negative gravitational potential is converted
to D(λ+2)/2 plus a controlled scalar-gradient mixing term. The
scalar deformation retains both the BF contribution and the actual
finite-hair backreaction. These expressions specialize to the
known Schwarzschild-AdS canonical angular coefficient and do not
require a frequency-independent vacuum field on the hairy branch.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore

def gravShift (d s Z lam : ℝ):= -d*s*(lam+2)/(2*Z)
def bfShift (r s γ : ℝ):=3*γ*r*s

def gravShiftJet (r d s Z p γ lam : ℝ):=
  -(lam+2)/2*((d*γ*r*p^2*s+d*(Z-γ*r*p^2*s))/Z-
    d*s*(2*(d+s)/r^2-2*γ*p^2*s)/Z^2)

def bfShiftJet (r s Z p γ : ℝ):=3*γ*(s+r*(Z-γ*r*p^2*s))

/-- Real radial expressions, written without complex coercions. -/
def driftR (r d s Z p γ lam : ℝ):=(Z^2*r^2+d*lam*s+2*γ*p^2*r^2*s^2-2*s^2)/(Z*r^2*s)
def gravR (r d s Z p b γ lam : ℝ):=
  -s*(4*Z^2*γ*p^2*r^4-4*Z*b*d*γ*p*r^4+d^2*lam^2+2*d^2*lam+
    2*d*γ*lam*p^2*r^2*s+4*d*γ*p^2*r^2*s-2*d*lam*s-4*d*s)/(2*Z^2*r^2)
def mixingR (r d Z p b γ : ℝ):= -2*γ*r^2*(p*Z-d*b)
def matterR (r d s p M γ lam : ℝ):=2*γ*(d*(lam+r^2*M)+4*γ*p^2*r^2*s)

def gravDeformed (r d s Z p b γ lam : ℝ):=
  d*(lam+2)/2-2*γ*r^2*s*p*(p*Z-d*b)/Z
def scalarDeformed (r d s Z p M γ lam : ℝ):=
  γ*(4*M*d*r^2+6*Z*r+4*d*lam+10*γ*p^2*r^2*s-3*s)/2

theorem exact_gravity_deformation {r s Z : ℝ} (rn : r≠0) (sn : s≠0) (zn : Z≠0) (d p b γ lam : ℝ) :
    shiftedGravity (driftR r d s Z p γ lam) (metricKinetic r s) (gravR r d s Z p b γ lam)
      (gravShift d s Z lam) (gravShiftJet r d s Z p γ lam)
      =gravDeformed r d s Z p b γ lam :=by
  dsimp [shiftedGravity,driftR,metricKinetic,gravR,gravShift,gravShiftJet,gravDeformed]
  field_simp [rn,sn,zn] <;> ring

theorem exact_scalar_deformation {r s γ : ℝ} (rn : r≠0) (sn : s≠0) (gn : γ≠0) (d Z p M lam : ℝ) :
    shiftedScalar (scalarKinetic r s γ) (matterR r d s p M γ lam) (bfShift r s γ)
      (bfShiftJet r s Z p γ)=scalarDeformed r d s Z p M γ lam:=by
  dsimp [shiftedScalar,scalarKinetic,matterR,bfShift,bfShiftJet,scalarDeformed]
  field_simp [rn,sn,gn] <;> ring

theorem gravity_mixing_form {r d s Z p b γ lam : ℝ} :
    gravDeformed r d s Z p b γ lam=d*(lam+2)/2+(s*p/Z)*mixingR r d Z p b γ:=by
  dsimp [gravDeformed,mixingR];ring

def vacuumSpeed (m r : ℝ):=r^2-1-m/r
def vacuumRedshift (m r : ℝ):=2*r+m/r^2

theorem vacuum_static_reduces {r : ℝ} (rn : r≠0) (m γ lam : ℝ) :
    gravDeformed r 1 (vacuumSpeed m r) (vacuumRedshift m r) 0 0 γ lam=(lam+2)/2 ∧
    mixingR r 1 (vacuumRedshift m r) 0 0 γ=0 ∧
    scalarDeformed r 1 (vacuumSpeed m r) (vacuumRedshift m r) 0 (-(9/4)) γ lam=
      2*γ*(lam+3/4+9*m/(4*r)):=by
  refine ⟨by simp [gravDeformed],by simp [mixingR],?_⟩
  dsimp [scalarDeformed,vacuumSpeed,vacuumRedshift];field_simp [rn] <;> ring

theorem deformed_positive_sector {r d s Z p b M γ lam : ℝ} {ε η : ℝ}
    (dp : 0<d) (ep : 0<ε) (vp : 0<η) (gr : d*ε≤gravDeformed r d s Z p b γ lam)
    (sc : η≤scalarDeformed r d s Z p M γ lam)
    (mix : (mixingR r d Z p b γ)^2<d*ε*η) :
    0<gravDeformed r d s Z p b γ lam ∧
    (mixingR r d Z p b γ)^2/gravDeformed r d s Z p b γ lam<scalarDeformed r d s Z p M γ lam:=by
  have gp:0<gravDeformed r d s Z p b γ lam:=(mul_pos dp ep).trans_le gr
  refine ⟨gp,?_⟩
  apply (div_lt_iff₀ gp).mpr
  have j:=mul_le_mul sc gr (mul_nonneg dp.le ep.le) (vp.le.trans sc)
  nlinarith

#print axioms exact_gravity_deformation
#print axioms exact_scalar_deformation
#print axioms vacuum_static_reduces
#print axioms deformed_positive_sector
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
