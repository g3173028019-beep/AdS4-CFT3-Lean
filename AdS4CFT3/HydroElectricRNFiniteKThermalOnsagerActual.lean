import AdS4CFT3.HydroElectricRNDyonicThermalACOnsager
import AdS4CFT3.HydroElectricRNFiniteKExtremalThermalTransportDC
/-!
# Actual hot and extremal transport obey full Onsager–Casimir reciprocity

The scalar response appearing below is the verified
genuine bulk optical field, not an arbitrary prescribed
conductivity. Opposite Hodge magnetic angles have the
same electrically charged representative background.
The four actual UV transport coefficients therefore have
the bilinear reciprocity at fixed physical complex frequency,
including their continuous DC extension for nonzero
magnetic field. No conjugation of the Fourier frequency
is intended.
-/
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
namespace HomogeneousOptical

theorem actual_hot_thermal_Onsager {a:ℝ} (ha:0<a) (hot:a<3) (μ c b:ℝ)
    (s Ex Ey Zx Zy e f v z:ℂ):
    e*thermoJX ha.le hot μ c b Ex Ey Zx Zy s+f*thermoJY ha.le hot μ c b Ex Ey Zx Zy s+
      v*thermoQX ha.le hot μ c b Ex Ey Zx Zy s+z*thermoQY ha.le hot μ c b Ex Ey Zx Zy s=
    Ex*thermoJX ha.le hot μ c (-b) e f v z s+Ey*thermoJY ha.le hot μ c (-b) e f v z s+
      Zx*thermoQX ha.le hot μ c (-b) e f v z s+Zy*thermoQY ha.le hot μ c (-b) e f v z s:=
  ThermalAC.thermal_Onsager_bilinear μ c b s (opticalGreen a ha.le hot s)
    (hotIncoherentCurve a ha.le hot s) Ex Ey Zx Zy e f v z

end HomogeneousOptical
namespace ExtremalAxial

theorem actual_extremal_thermal_Onsager (μ c b:ℝ) (s Ex Ey Zx Zy e f v z:ℂ):
    e*extThermalJX μ c b Ex Ey Zx Zy s+f*extThermalJY μ c b Ex Ey Zx Zy s+
      v*extThermalQX μ c b Ex Ey Zx Zy s+z*extThermalQY μ c b Ex Ey Zx Zy s=
    Ex*extThermalJX μ c (-b) e f v z s+Ey*extThermalJY μ c (-b) e f v z s+
      Zx*extThermalQX μ c (-b) e f v z s+Zy*extThermalQY μ c (-b) e f v z s:=
  ThermalAC.thermal_Onsager_bilinear μ c b s (thresholdOpticalGreen s)
    (thresholdOpticalIncoherent s) Ex Ey Zx Zy e f v z

end ExtremalAxial
end AdS4CFT3.Planar.Hydro.FiniteKStability
