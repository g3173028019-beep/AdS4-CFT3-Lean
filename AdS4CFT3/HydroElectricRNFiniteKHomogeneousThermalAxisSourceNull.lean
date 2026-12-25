import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalLabCalibration
import AdS4CFT3.HydroElectricRNDyonicThermalACAxisPower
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

theorem thermal_zero_original_sources {c b:ℝ} (angle:c^2+b^2=1) {s σ:ℂ}
    (s0:s≠0) (p:0<σ.re) (μ:ℝ) (Ex Ey Zx Zy:ℂ):
    let V:=-(μ:ℂ)
    let Bx:=ThermalAC.metricSource s Zx
    let By:=ThermalAC.metricSource s Zy
    let ex:=ThermalAC.normElectric μ c Ex Zx
    let ey:=ThermalAC.normElectric μ c Ey Zy
    let x:=ThermalAC.labX c b σ V Bx By ex ey
    let y:=ThermalAC.labY c b σ V Bx By ex ey
    (x=0∧y=0)↔
      (Ex=2*(μ:ℂ)*(c:ℂ)*Zx+2*(μ:ℂ)*(b:ℂ)*(Zy/s)∧
        Ey=2*(μ:ℂ)*(c:ℂ)*Zy-2*(μ:ℂ)*(b:ℂ)*(Zx/s)):=by
  let V:=-(μ:ℂ)
  let Bx:=ThermalAC.metricSource s Zx
  let By:=ThermalAC.metricSource s Zy
  let ex:=ThermalAC.normElectric μ c Ex Zx
  let ey:=ThermalAC.normElectric μ c Ey Zy
  let x:=ThermalAC.labX c b σ V Bx By ex ey
  let y:=ThermalAC.labY c b σ V Bx By ex ey
  have d:=ext_lab_den_nonzero p p angle
  have ZX:V*Bx=(μ:ℂ)*(Zx/s):=by simp [V,Bx,ThermalAC.metricSource];ring
  have ZY:V*By=(μ:ℂ)*(Zy/s):=by simp [V,By,ThermalAC.metricSource];ring
  obtain ⟨X,Y,_,_,_,_⟩:=dual_metric_lab_source_graph (V:=V) (Z:=V)
    (W:=0) (T:=0) (M:=0) (N:=0) angle d Bx By ex ey
  rw [←thermalLabOrigX_eq,←thermalLabOrigY_eq] at X Y
  change (c:ℂ)*x+(b:ℂ)*(σ*y+V*By)=ex at X
  change (c:ℂ)*y-(b:ℂ)*(σ*x+V*Bx)=ey at Y
  change (x=0∧y=0)↔_
  constructor
  · rintro ⟨P,Q⟩
    rw [P,Q,ZY] at X
    rw [P,Q,ZX] at Y
    unfold ex ThermalAC.normElectric at X
    unfold ey ThermalAC.normElectric at Y
    constructor
    · linear_combination (norm:=ring) -2*X
    · linear_combination (norm:=ring) -2*Y
  · rintro ⟨P,Q⟩
    have ex0:(b:ℂ)*V*By=ex:=by
      unfold ex ThermalAC.normElectric
      rw [P,show (b:ℂ)*V*By=(b:ℂ)*(V*By) by ring,ZY]
      ring
    have ey0:-(b:ℂ)*V*Bx=ey:=by
      unfold ey ThermalAC.normElectric
      rw [Q,show -(b:ℂ)*V*Bx=-(b:ℂ)*(V*Bx) by ring,ZX]
      ring
    have U:(c:ℂ)*0+(b:ℂ)*(σ*0+V*By)=ex:=by simpa [mul_assoc] using ex0
    have W:(c:ℂ)*0-(b:ℂ)*(σ*0+V*Bx)=ey:=by simpa [mul_assoc] using ey0
    obtain ⟨E,F⟩:=dual_metric_lab_unique d Bx By ex ey 0 0 U W
    rw [←thermalLabOrigX_eq] at E
    rw [←thermalLabOrigY_eq] at F
    exact ⟨E.symm,F.symm⟩


end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
