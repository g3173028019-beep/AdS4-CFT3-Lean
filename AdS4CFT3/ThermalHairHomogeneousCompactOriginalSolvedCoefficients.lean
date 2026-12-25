import AdS4CFT3.ThermalHairHomogeneousLegacyCompactOnShellRows

/-! # Explicit solved compact-coordinate Einstein--KG coefficients

The compact inverse radius r=R/√u and ordinary radial
Jacobian u_r=−2u/r determine the literal original compact
mass and lapse equations, and the physical momentum and
its derivative. On u∈(0,1) all inverses used here are
regular. Solving the nonlinear equations for these
coefficients is algebraic; no linearized equation
or additional momentum profile is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

def compactOriginalRadius (R:ℝ→ℝ) (s u:ℝ):ℝ:=legacyCompactInverseAreal (R s) u
def compactOriginalJacobian (R:ℝ→ℝ) (s u:ℝ):ℝ:= -2*u/compactOriginalRadius R s u
def compactOriginalInverseJacobian (R:ℝ→ℝ) (s u:ℝ):ℝ:= -compactOriginalRadius R s u/(2*u)
def compactOriginalBlackening (R:ℝ→ℝ) (m:ℝ→ℝ→ℝ) (s u:ℝ):ℝ:=
  let r:=compactOriginalRadius R s u
  r^2-1-2*m s u/r

def compactOriginalMassSlope (γ h:ℝ) (R:ℝ→ℝ) (m φ gφ:ℝ→ℝ→ℝ) (s u:ℝ):ℝ:=
  γ*(compactOriginalRadius R s u)^2*
    (compactOriginalBlackening R m s u*(gφ s u*compactOriginalJacobian R s u)^2/2+
      qBFPotential h (φ s u))*compactOriginalInverseJacobian R s u

def compactOriginalLapseSlope (γ:ℝ) (R:ℝ→ℝ) (gφ:ℝ→ℝ→ℝ) (s u:ℝ):ℝ:=
  -(γ*compactOriginalRadius R s u)*(gφ s u*compactOriginalJacobian R s u)^2*
    compactOriginalInverseJacobian R s u

def compactOriginalMomentum (R:ℝ→ℝ) (m χ gφ:ℝ→ℝ→ℝ) (s u:ℝ):ℝ:=
  Real.exp (-(χ s u))*(compactOriginalRadius R s u)^2*compactOriginalBlackening R m s u*
    (gφ s u*compactOriginalJacobian R s u)

def compactOriginalMomentumSlope (h:ℝ) (R:ℝ→ℝ) (χ φ:ℝ→ℝ→ℝ) (s u:ℝ):ℝ:=
  Real.exp (-(χ s u))*(compactOriginalRadius R s u)^2*qBFQuarticForce h (φ s u)*
    compactOriginalInverseJacobian R s u

theorem compactOriginalRadius_pos {R:ℝ→ℝ} {s u:ℝ} (Rp:0<R s) (up:0<u):
    0<compactOriginalRadius R s u:=div_pos Rp (Real.sqrt_pos.2 up)

theorem compactOriginalJacobian_cancel {R:ℝ→ℝ} {s u:ℝ} (Rp:0<R s) (up:0<u):
    compactOriginalInverseJacobian R s u*compactOriginalJacobian R s u=1:=by
  have rn:compactOriginalRadius R s u≠0:=(compactOriginalRadius_pos Rp up).ne'
  unfold compactOriginalInverseJacobian compactOriginalJacobian
  field_simp [rn,up.ne']

theorem compactOriginalMassJacobian_equations
    (γ h:ℝ) (R:ℝ→ℝ) (m χ φ gφ:ℝ→ℝ→ℝ) (s:ℝ) (Rp:0<R s):
    LegacyCompactOnShellRows γ (qBFPotential h) (qBFQuarticForce h) R m χ φ
      (compactOriginalMomentum R m χ gφ) (compactOriginalMassSlope γ h R m φ gφ)
      (compactOriginalLapseSlope γ R gφ) gφ (compactOriginalMomentumSlope h R χ φ) s:=by
  constructor
  · intro u U
    change compactOriginalMassSlope γ h R m φ gφ s u*compactOriginalJacobian R s u=_
    unfold compactOriginalMassSlope
    rw [mul_assoc,compactOriginalJacobian_cancel Rp U.1,mul_one]
    rfl
  · intro u U
    change compactOriginalLapseSlope γ R gφ s u*compactOriginalJacobian R s u=_
    unfold compactOriginalLapseSlope
    rw [mul_assoc,compactOriginalJacobian_cancel Rp U.1,mul_one]
    rfl
  · intro u _
    rfl
  · intro u U
    change compactOriginalMomentumSlope h R χ φ s u*compactOriginalJacobian R s u=_
    unfold compactOriginalMomentumSlope
    rw [mul_assoc,compactOriginalJacobian_cancel Rp U.1,mul_one]
    rfl

#print axioms compactOriginalMassJacobian_equations
end AdS4CFT3.Scalar.Thermal.Homogeneous
