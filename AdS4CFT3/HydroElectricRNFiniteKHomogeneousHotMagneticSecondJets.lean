import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalIncoherent
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotDyonicDC
import AdS4CFT3.HydroElectricRNDyonicMagneticSecondJetAlgebra
/-!
# Actual finite-B second low-frequency electrical jets

The physical hot dyonic homogeneous conductivity is the
same causal optical curve after the genuine Hodge
source inversion. Its longitudinal O(s²) remainder
and Hall O(s²) remainder are exactly expressible
through the previously verified true pole-subtracted
optical radial moment. No unspecified Taylor data enter.
Closed causal complex approach includes the physical
Fourier ray s=−iω, with the corresponding sign of s².
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open HomogeneousStatic ExtremalLab

def actualMagneticLong (a:ℝ) (ha:0≤a) (hot:a<3) (c b:ℝ) (s:ℂ):ℂ:=
  -s*opticalGreen a ha hot s/hotDyonicDen a ha hot c b s
def actualMagneticHall (a:ℝ) (ha:0≤a) (hot:a<3) (c b:ℝ) (s:ℂ):ℂ:=
  (c:ℂ)*(b:ℂ)*(opticalGreen a ha hot s^2-s^2)/hotDyonicDen a ha hot c b s

theorem actual_magnetic_second_jet_limits {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0):
    Tendsto (fun s=>(actualMagneticLong a ha.le hot c b s-s/((b:ℂ)^2*(gamma a:ℂ)))/s^2)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (-(1-(gamma a:ℂ))^2/((b:ℂ)^2*(gamma a:ℂ)^2)))∧
    Tendsto (fun s=>(actualMagneticHall a ha.le hot c b s-(c:ℂ)/(b:ℂ))/s^2)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (-(c:ℂ)/((b:ℂ)^3*(gamma a:ℂ)^2))) :=by
  let l:=𝓝[closedRight∩({0}ᶜ:Set ℂ)] (0:ℂ)
  have g0:(gamma a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold gamma;positivity)
  have Z:(0:ℂ)∈closedRight:=by simp [closedRight]
  have F:l≤𝓝[closedRight] 0:=nhdsWithin_mono _ inter_subset_left
  have G:=((actual_optical_green_regular ha.le hot).1 0 Z).tendsto
  rw [actual_optical_green_static ha.le hot] at G
  have I:=((actual_hot_incoherent_closed ha.le hot) 0 Z).tendsto
  rw [actual_hot_incoherent_value ha.le hot] at I
  have T:Tendsto (fun s:ℂ=>s) l (𝓝 0):=nhdsWithin_le_nhds
  have E:∀ᶠ s in l,s≠0∧ThermalAC.denom c b s (opticalGreen a ha.le hot s)≠0∧
    opticalGreen a ha.le hot s+(gamma a:ℂ)= -s*hotIncoherentCurve a ha.le hot s:=by
    filter_upwards [self_mem_nhdsWithin] with s S
    exact ⟨by simpa using S.2,actual_hot_dyonic_homogeneous_no_pole ha hot angle b0 S.1,
      actual_hot_incoherent_exact ha.le hot S.1⟩
  exact ThermalAC.magnetic_second_limits T (G.mono_left F) (I.mono_left F) angle b0 g0 E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
