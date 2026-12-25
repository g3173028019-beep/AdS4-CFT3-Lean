import AdS4CFT3.HydroElectricRNFiniteKHotSoundPeakMatrixCore
/-! Exact conversion from the previous sound-scaled four-row theorem to the resonant amplitude scale. -/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem sound_peak_rows_exact (a ε K ν p m P M:ℂ) (E:K=ε^2):
    let R:=response a K ν p m P M
    let T:=response a K ν p m (ε*P) (ε*M)
    K*T.energyMetric=ε^3*R.energyMetric∧
    K*T.energyElectric=ε^3*R.energyElectric∧
    K*(T.densityMetric-a/(2*ν*K))=ε^3*(R.densityMetric-a/(2*ν*K))∧
    K*T.densityElectric=ε^3*R.densityElectric:=by
  let R:=response a K ν p m P M
  let T:=response a K ν p m (ε*P) (ε*M)
  obtain ⟨A,B,C,D⟩:=sound_amplitude_linear_rows a K ν p m P M ε
  have eu:(T.energyMetric)=ε*R.energyMetric:=A
  have ee:(T.energyElectric)=ε*R.energyElectric:=B
  have dm:T.densityMetric-a/(2*ν*K)=ε*(R.densityMetric-a/(2*ν*K)):=C
  have de:T.densityElectric=ε*R.densityElectric:=D
  change K*T.energyMetric=ε^3*R.energyMetric∧K*T.energyElectric=ε^3*R.energyElectric∧
    K*(T.densityMetric-a/(2*ν*K))=ε^3*(R.densityMetric-a/(2*ν*K))∧
    K*T.densityElectric=ε^3*R.densityElectric
  have Z:K*ε=ε^3:=by rw [E];ring
  have Tmul (x:ℂ):K*(ε*x)=ε^3*x:=(mul_assoc K ε x).symm.trans (congrArg (fun r=>r*x) Z)
  rw [eu,ee,dm,de]
  exact ⟨Tmul _,Tmul _,Tmul _,Tmul _⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
