import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalAxisPower
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalAxisSourceNull
import AdS4CFT3.HydroElectricRNDyonicThermalACAxisNullCore
/-!
# Exact null subspace of the actual hot thermoelectric absorption

Strictly positive electrical representative absorption
does not mean the full four-source thermoelectric form
is positive definite. Its null subspace has two complex
coherent metric drives. For each thermal pair it fixes a
unique compensating physical electric source. This is an
exact nondissipative family at each nonzero Fourier frequency.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open ExtremalLab

theorem actual_hot_thermal_axis_null {a μ:ℝ} (ha:0<a) (hot:a<3)
    (μ0:0<μ) (ma:μ^2=a) {s:ℂ} (axis:s.re=0) (s0:s≠0)
    {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (Ex Ey Zx Zy:ℂ):
    ThermalAC.thermalPower Ex Ey Zx Zy
      (thermoJX ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoJY ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQX ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQY ha.le hot μ c b Ex Ey Zx Zy s)=0↔
    (Ex=2*(μ:ℂ)*(c:ℂ)*Zx+2*(μ:ℂ)*(b:ℂ)*(Zy/s)∧
      Ey=2*(μ:ℂ)*(c:ℂ)*Zy-2*(μ:ℂ)*(b:ℂ)*(Zx/s)):=by
  let σ:=opticalSigma a ha.le hot s
  let x:=ThermalAC.labX c b σ (-(μ:ℂ)) (ThermalAC.metricSource s Zx)
    (ThermalAC.metricSource s Zy) (ThermalAC.normElectric μ c Ex Zx)
    (ThermalAC.normElectric μ c Ey Zy)
  let y:=ThermalAC.labY c b σ (-(μ:ℂ)) (ThermalAC.metricSource s Zx)
    (ThermalAC.metricSource s Zy) (ThermalAC.normElectric μ c Ex Zx)
    (ThermalAC.normElectric μ c Ey Zy)
  have S:s∈closedRight:=by simp [closedRight,axis]
  have p:0<σ.re:=actual_optical_sigma_positive ha hot S s0
  have H:ThermalAC.thermalPower Ex Ey Zx Zy
      (thermoJX ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoJY ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQX ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQY ha.le hot μ c b Ex Ey Zx Zy s)=4*σ.re*(normSq x+normSq y):=
    (actual_hot_thermal_axis_power ha hot μ0 ma axis s0 angle b0 Ex Ey Zx Zy).1
  have Z:(x=0∧y=0)↔
      (Ex=2*(μ:ℂ)*(c:ℂ)*Zx+2*(μ:ℂ)*(b:ℂ)*(Zy/s)∧
      Ey=2*(μ:ℂ)*(c:ℂ)*Zy-2*(μ:ℂ)*(b:ℂ)*(Zx/s)):=
    thermal_zero_original_sources angle s0 p μ Ex Ey Zx Zy
  have E:(ThermalAC.thermalPower Ex Ey Zx Zy
      (thermoJX ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoJY ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQX ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQY ha.le hot μ c b Ex Ey Zx Zy s)=0)↔4*σ.re*(normSq x+normSq y)=0:=
    Iff.of_eq (congrArg (fun r:ℝ=>r=0) H)
  exact E.trans ((ThermalAC.axis_absorption_zero_iff p x y).trans Z)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
