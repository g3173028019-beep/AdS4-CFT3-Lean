import AdS4CFT3.HydroElectricRNDyonicThermalACOpenCircuit
/-!
# Exact four-source thermal reciprocity with reversed magnetic field

Both thermoelectric off-diagonal blocks must agree with
each other's transpose after magnetic reversal. That is
a complex bilinear relation for retarded response at the
same frequency, not a reality/Hermitian assertion. The
energy metric contact and equilibrium magnetization
terms are retained throughout. The four transport rows
are shown to have the same electric/heat cross coefficients.
-/
noncomputable section
set_option maxHeartbeats 400000
open Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

def thermoLong (μ c b:ℝ) (s G:ℂ):ℂ:=transportJX μ c b s G 0 0 1 0
def thermoHall (μ c b:ℝ) (s G:ℂ):ℂ:=transportJX μ c b s G 0 0 0 1
def heatLong (μ c b:ℝ) (s G Iq:ℂ):ℂ:=transportQX μ c b s G Iq 0 0 1 0
def heatHall (μ c b:ℝ) (s G Iq:ℂ):ℂ:=transportQX μ c b s G Iq 0 0 0 1

theorem thermal_four_source_coefficients (μ c b:ℝ) (s G Iq Ex Ey Zx Zy:ℂ):
    let L:=electricalL c b s G
    let H:=electricalH c b s G
    let A:=thermoLong μ c b s G
    let D:=thermoHall μ c b s G
    let K:=heatLong μ c b s G Iq
    let N:=heatHall μ c b s G Iq
    transportJX μ c b s G Ex Ey Zx Zy=L*Ex+H*Ey+A*Zx+D*Zy∧
    transportJY μ c b s G Ex Ey Zx Zy= -H*Ex+L*Ey-D*Zx+A*Zy∧
    transportQX μ c b s G Iq Ex Ey Zx Zy=A*Ex+D*Ey+K*Zx+N*Zy∧
    transportQY μ c b s G Iq Ex Ey Zx Zy= -D*Ex+A*Ey-N*Zx+K*Zy:=by
  dsimp only
  unfold electricalL electricalH thermoLong thermoHall heatLong heatHall
    transportJX transportJY transportQX transportQY rawHeatX rawHeatY
    rawEnergyX rawEnergyY rawJX rawJY normElectric
  constructor
  · ring
  constructor
  · ring
  constructor <;>ring

theorem thermal_magnetic_reversal (μ c b:ℝ) (s G Iq:ℂ):
    electricalL c (-b) s G=electricalL c b s G∧
    electricalH c (-b) s G= -electricalH c b s G∧
    thermoLong μ c (-b) s G=thermoLong μ c b s G∧
    thermoHall μ c (-b) s G= -thermoHall μ c b s G∧
    heatLong μ c (-b) s G Iq=heatLong μ c b s G Iq∧
    heatHall μ c (-b) s G Iq= -heatHall μ c b s G Iq:=by
  unfold electricalL electricalH thermoLong thermoHall heatLong heatHall
    transportJX transportQX rawHeatX rawEnergyX rawJX normElectric energyReg
    csMagnetization thermalMagnetization denom
  simp only [ofReal_neg,neg_sq]
  constructor
  · trivial
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;>ring

theorem thermal_Onsager_bilinear (μ c b:ℝ) (s G Iq Ex Ey Zx Zy e f v z:ℂ):
    e*transportJX μ c b s G Ex Ey Zx Zy+f*transportJY μ c b s G Ex Ey Zx Zy+
      v*transportQX μ c b s G Iq Ex Ey Zx Zy+z*transportQY μ c b s G Iq Ex Ey Zx Zy=
    Ex*transportJX μ c (-b) s G e f v z+Ey*transportJY μ c (-b) s G e f v z+
      Zx*transportQX μ c (-b) s G Iq e f v z+Zy*transportQY μ c (-b) s G Iq e f v z:=by
  obtain ⟨J,K,Q,R⟩:=thermal_four_source_coefficients μ c b s G Iq Ex Ey Zx Zy
  obtain ⟨j,k,q,r⟩:=thermal_four_source_coefficients μ c (-b) s G Iq e f v z
  obtain ⟨L,H,A,D,U,N⟩:=thermal_magnetic_reversal μ c b s G Iq
  rw [J,K,Q,R,j,k,q,r,L,H,A,D,U,N]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
