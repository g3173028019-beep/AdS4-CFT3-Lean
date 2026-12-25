import AdS4CFT3.HydroElectricRNFiniteKHotStaticIsothermalPhysical
import AdS4CFT3.HydroElectricRNFiniteKHotDyonicPotentialSourceFields
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentPhysicalPath
/-!
# Actual static CFT susceptibility for the original Maxwell potential
At fixed μ and nonzero q, impose only a static original
temporal Maxwell source x and zero boundary metric source.
The full genuine ingoing covariant Einstein--Maxwell solution
has UV density coefficient −K R_zz x and energy K R_Ez x.
As q→0 this density coefficient tends χ_T x and energy to
−8μx/3 in the same verified Maxwell/metric normalization.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar HotAxial HotShearHydro

lemma static_electric_causal:(0:ℂ)∈closedRight:=by simp [closedRight]

def staticOriginalDensity (F:PhysicalFamily) (x:ℂ):ℂ:=
  -hotChargeReadout F (hotMetricDrive F 0) (F.normal static_electric_causal
    (hotMetricDrive F 0) (hotPotentialDrive x))
def staticOriginalEnergy (F:PhysicalFamily) (x:ℂ):ℂ:=
  (F.normal static_electric_causal (hotMetricDrive F 0) (hotPotentialDrive x)).tt

theorem actual_static_original_readout (F:PhysicalFamily) (x:ℂ):
    staticOriginalDensity F x= -(F.K:ℂ)*(F.densities static_electric_causal).densityElectric*x∧
    staticOriginalEnergy F x=(F.K:ℂ)*(F.densities static_electric_causal).energyElectric*x:=by
  have H:=hot_normal_physical_of_potential F static_electric_causal 0 x
  unfold staticOriginalDensity staticOriginalEnergy
  exact ⟨by simpa only [mul_zero,add_zero] using H.2,
    by simpa only [hotEnergyPotential,mul_zero,add_zero] using H.1⟩

theorem actual_static_original_covariant_UV (F:PhysicalFamily) (x:ℂ):
    ∃ψ ψd v vd:ℝ→ℂ,
      ActualEFDirectOn F 0 ψ ψd v vd∧
      Tendsto (hotScaledLongDensity F 0 ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 (staticOriginalDensity F x)):=by
  obtain ⟨ψ,ψd,v,vd,L,B,_,_,_,C⟩:=F.actual_EF_FullCovariant static_electric_causal
    (hotMetricDrive F 0) (hotPotentialDrive x)
  exact ⟨ψ,ψd,v,vd,C,(actual_hot_scaled_longitudinal_UV F static_electric_causal L B).2.2⟩

theorem actual_static_original_isothermal_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {μ:ℝ} (μ0:0<μ) (hot:μ^2<3) {q:ι→ℝ} (q0:∀i,q i≠0) (QL:Tendsto q l (𝓝 0)) (x:ℂ):
    let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
    Tendsto (fun i=>staticOriginalDensity (F i) x) l (𝓝 ((isothermalSusceptibility (μ^2):ℂ)*x))∧
    Tendsto (fun i=>staticOriginalEnergy (F i) x) l (𝓝 (-8*(μ:ℂ)/3*x)):=by
  let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
  let K:=fun i=>(F i).K
  have a0:0<μ^2:=sq_pos_of_pos μ0
  have KL:Tendsto K l (𝓝 0):=incoherent_path_K_limit μ0 hot q0 QL
  have H:=actual_hot_static_full_density_matrix a0 hot μ0.ne' (fun i=>(F i).Kpos) KL
  let R:=fun i=>densityCurve a0.le hot (F i).Kpos μ 0
  have A:Tendsto (fun i=> -(K i:ℂ)*(R i).densityElectric) l
      (𝓝 (isothermalSusceptibility (μ^2):ℂ)):=H.2.2.2
  have B:Tendsto (fun i=>(K i:ℂ)*(R i).energyElectric) l (𝓝 (-8*(μ:ℂ)/3)):=H.2.1
  have E:∀i,R i=(F i).densities static_electric_causal:=by
    intro i
    exact actual_density_curve a0.le hot (F i).Kpos μ static_electric_causal
  constructor
  · apply (A.mul_const x).congr'
    exact Eventually.of_forall (fun i=>by
      change -(K i:ℂ)*(R i).densityElectric*x=staticOriginalDensity (F i) x
      rw [E i]
      exact (actual_static_original_readout (F i) x).1.symm)
  · apply (B.mul_const x).congr'
    exact Eventually.of_forall (fun i=>by
      change (K i:ℂ)*(R i).energyElectric*x=staticOriginalEnergy (F i) x
      rw [E i]
      exact (actual_static_original_readout (F i) x).2.symm)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
