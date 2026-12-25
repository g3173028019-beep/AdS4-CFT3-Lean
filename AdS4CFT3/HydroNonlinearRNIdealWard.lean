import AdS4CFT3.HydroNonlinearRNForceChart

/-!
# Nonlinear planar Ward equations of the boosted RN plasma

The assumed hydrodynamic input is the leading-gradient perfect-fluid
constitutive tensor of the 2+1-dimensional charged thermal state.
Its equation of state, density and entropy are those already derived
from the specific black brane. All expressions below refer to a
one-dimensional longitudinal flow invariant in the spectator direction;
they are not dissipative bulk shock profiles.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

abbrev Covector := ℝ × ℝ

/-- Timelike and spacelike directional derivatives in the fluid frame. -/
def along (y : ℝ) (d : Covector) := Real.cosh y*d.1+Real.sinh y*d.2
def across (y : ℝ) (d : Covector) := Real.sinh y*d.1+Real.cosh y*d.2

def energyLab (p y : ℝ) := p*(3*Real.cosh y^2-1)
def momentumLab (p y : ℝ) := 3*p*Real.sinh y*Real.cosh y
def stressLab (p y : ℝ) := p*(3*Real.sinh y^2+1)
def densityLab (n y : ℝ) := n*Real.cosh y
def currentLab (n y : ℝ) := n*Real.sinh y

theorem rest_tensor (Q r : ℝ) :
    energyLab (RN.pressure Q r) 0=Grand.energy Q r ∧
    momentumLab (RN.pressure Q r) 0=0 ∧ stressLab (RN.pressure Q r) 0=RN.pressure Q r ∧
    densityLab (RN.numberDensity Q r) 0=RN.numberDensity Q r ∧ currentLab (RN.numberDensity Q r) 0=0 := by
  simp [energyLab,momentumLab,stressLab,densityLab,currentLab,Grand.energy]; ring

theorem conformal_trace (p y : ℝ) : -energyLab p y+stressLab p y+p=0 := by
  unfold energyLab stressLab
  linear_combination (norm:=ring) -3*p*Real.cosh_sq_sub_sinh_sq y

/-- Lab divergences of energy, momentum and charge, written against
the actual local gradients of pressure, rapidity and rest density. -/
def energyWard (p y : ℝ) (dp dy : Covector) :=
  (3*Real.cosh y^2-1)*dp.1+6*p*Real.cosh y*Real.sinh y*dy.1+
  3*Real.cosh y*Real.sinh y*dp.2+3*p*(Real.cosh y^2+Real.sinh y^2)*dy.2
def momentumWard (p y : ℝ) (dp dy : Covector) :=
  3*Real.cosh y*Real.sinh y*dp.1+3*p*(Real.cosh y^2+Real.sinh y^2)*dy.1+
  (1+3*Real.sinh y^2)*dp.2+6*p*Real.cosh y*Real.sinh y*dy.2
def chargeWard (n y : ℝ) (dn dy : Covector) :=
  along y dn+n*across y dy

theorem projected_energy (p y : ℝ) (dp dy : Covector) :
    Real.cosh y*energyWard p y dp dy-Real.sinh y*momentumWard p y dp dy=
      2*along y dp+3*p*across y dy := by
  unfold energyWard momentumWard along across
  linear_combination (norm:=ring) (3*Real.cosh y*dp.1+3*Real.sinh y*dp.2+
    3*p*Real.sinh y*dy.1+3*p*Real.cosh y*dy.2)*Real.cosh_sq_sub_sinh_sq y

theorem projected_momentum (p y : ℝ) (dp dy : Covector) :
    Real.cosh y*momentumWard p y dp dy-Real.sinh y*energyWard p y dp dy=
      across y dp+3*p*along y dy := by
  unfold energyWard momentumWard along across
  linear_combination (norm:=ring) (3*p*Real.cosh y*dy.1+3*p*Real.sinh y*dy.2)*Real.cosh_sq_sub_sinh_sq y

theorem energy_momentum_iff (p y : ℝ) (dp dy : Covector) :
    (energyWard p y dp dy=0 ∧ momentumWard p y dp dy=0) ↔
      (2*along y dp+3*p*across y dy=0 ∧ across y dp+3*p*along y dy=0) := by
  rw [←projected_energy,←projected_momentum]
  let E:=energyWard p y dp dy; let M:=momentumWard p y dp dy
  change (E=0 ∧ M=0) ↔ Real.cosh y*E-Real.sinh y*M=0 ∧ Real.cosh y*M-Real.sinh y*E=0
  constructor
  · rintro ⟨e,m⟩; simp [e,m]
  rintro ⟨e,m⟩
  constructor
  · linear_combination (norm:=ring) Real.cosh y*e+Real.sinh y*m-E*Real.cosh_sq_sub_sinh_sq y
  · linear_combination (norm:=ring) Real.sinh y*e+Real.cosh y*m-M*Real.cosh_sq_sub_sinh_sq y

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
