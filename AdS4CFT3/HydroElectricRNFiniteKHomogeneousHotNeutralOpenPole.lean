import AdS4CFT3.HydroElectricRNDyonicThermalACNeutralOpen
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalOpenCircuit
/-!
# Actual neutral magnetic open-circuit voltage diverges as 1/s

At zero laboratory electric density (c=0), all nonzero
causal frequencies still have the genuine unique open
circuit with the same actual thermal bulk solution.
The closed causal low-frequency limit of s times the
required voltage is the nonzero thermal Hall vector for
nonzero thermal drive at a hot state. Hence the neutral
stationary open circuit cannot be obtained by treating a
density-divided Seebeck coefficient as finite.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical

theorem actual_hot_neutral_open_voltage_residue {a μ:ℝ} (ha:0<a) (hot:a<3)
    (μ0:0<μ) (ma:μ^2=a) {b:ℝ} (B:b^2=1) (Zx Zy:ℂ):
    Tendsto (fun s=>s*hotOpenEX ha.le hot μ 0 b Zx Zy s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 ((HomogeneousStatic.gamma a:ℂ)*ThermalAC.thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Zy))∧
    Tendsto (fun s=>s*hotOpenEY ha.le hot μ 0 b Zx Zy s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (-(HomogeneousStatic.gamma a:ℂ)*ThermalAC.thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Zx)):=by
  have b0:b≠0:=by intro e;rw [e] at B;norm_num at B
  have A:(0:ℝ)^2+b^2=1:=by simpa using B
  obtain ⟨X,Y,_,_⟩:=hot_thermal_curves_closed ha hot μ A b0 0 0 Zx Zy
  obtain ⟨x,y,_,_⟩:=actual_hot_thermal_DC_values μ0 ma ha hot A b0 0 0 Zx Zy
  have Z:(0:ℂ)∈closedRight:=by simp [closedRight]
  have F:𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0≤𝓝[closedRight] 0:=nhdsWithin_mono _ inter_subset_left
  have G:=((actual_optical_green_regular ha.le hot).1 0 Z).tendsto
  rw [actual_optical_green_static ha.le hot] at G
  have TX:=(X 0 Z).tendsto
  have TY:=(Y 0 Z).tendsto
  rw [x] at TX
  rw [y] at TY
  have P:=G.mul TX
  have Q:=G.mul TY
  have e:(-(HomogeneousStatic.gamma a:ℂ))*(-(0:ℂ)/(b:ℂ)*0-ThermalAC.thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Zy)=
      (HomogeneousStatic.gamma a:ℂ)*ThermalAC.thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Zy:=by ring
  have f:(-(HomogeneousStatic.gamma a:ℂ))*((0:ℂ)/(b:ℂ)*0+ThermalAC.thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Zx)=
      -(HomogeneousStatic.gamma a:ℂ)*ThermalAC.thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Zx:=by ring
  simp only [Complex.ofReal_zero] at P Q
  rw [e] at P
  rw [f] at Q
  constructor
  · apply (P.mono_left F).congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    have s0:s≠0:=by simpa using S.2
    have G0:opticalGreen a ha.le hot s≠0:=by
      intro z
      have p:=actual_optical_sigma_positive ha hot S.1 s0
      unfold opticalSigma at p
      rw [z,zero_div,zero_re] at p
      exact p.false
    exact (ThermalAC.neutral_open_exact μ B s0 G0 Zx Zy).1.symm
  · apply (Q.mono_left F).congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    have s0:s≠0:=by simpa using S.2
    have G0:opticalGreen a ha.le hot s≠0:=by
      intro z
      have p:=actual_optical_sigma_positive ha hot S.1 s0
      unfold opticalSigma at p
      rw [z,zero_div,zero_re] at p
      exact p.false
    exact (ThermalAC.neutral_open_exact μ B s0 G0 Zx Zy).2.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
