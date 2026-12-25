import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalWronskian
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalMoment
/-!
# Exact true incoherent conductivity, all causal approaches to zero

The static-to-dynamic Wronskian quotient has a continuous
actual radial-moment extension to the closed half-plane.
Its zero-frequency value is minus the square of the exact
normalized static horizon amplitude. Thus the true
pole-subtracted optical conductivity tends to
(1−γ)²=[(3−a)/(3(1+a))]² along *any* causal complex
approach, rather than just a Fourier ray or an assumed
analytic expansion. This is the decisive dissipative
input for the finite magnetic AC-to-DC thermal Ward limit.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open HomogeneousStatic

def hotIncoherentCurve (a:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  2*(1-(gamma a:ℂ))*hotUnitField a ha hot s 1+
    2*(gamma a:ℂ)*hotUnitMoment a ha hot s-1

lemma actual_hot_incoherent_exact {a:ℝ} (ha:0≤a) (hot:a<3)
    {s:ℂ} (S:s∈closedRight):
    opticalGreen a ha hot s+(gamma a:ℂ)= -s*hotIncoherentCurve a ha hot s:=by
  obtain ⟨A,src,G⟩:=hotUnit_actual ha hot S
  have E:=actual_hot_optical_Wronskian ha A src
  rw [G,←hotUnit_moment_eq] at E
  unfold hotIncoherentCurve
  linear_combination (norm:=ring) E

theorem actual_hot_incoherent_closed {a:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousOn (hotIncoherentCurve a ha hot) closedRight:=
  (((hotUnit_field_closed ha hot (show (1:ℝ)∈Icc 0 1 by norm_num)).const_mul _).add
    ((hotUnit_moment_closed ha hot).const_mul _)).sub continuousOn_const

theorem actual_hot_incoherent_value {a:ℝ} (ha:0≤a) (hot:a<3):
    hotIncoherentCurve a ha hot 0=(1-(gamma a:ℂ))^2:=by
  obtain ⟨X,Y⟩:=hotUnit_static_moment ha hot
  rw [hotIncoherentCurve,X,Y]
  ring

theorem actual_hot_optical_incoherent_limit {a:ℝ} (ha:0≤a) (hot:a<3):
    Tendsto (fun s=>opticalSigma a ha hot s-(gamma a:ℂ)/s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 ((1-(gamma a:ℂ))^2)):=by
  have E:=((actual_hot_incoherent_closed ha hot) 0 (by simp [closedRight])).tendsto
  rw [actual_hot_incoherent_value ha hot] at E
  apply (E.mono_left (nhdsWithin_mono _ inter_subset_left)).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  have s0:s≠0:=by simpa using S.2
  have H:=actual_hot_incoherent_exact ha hot S.1
  unfold opticalSigma
  field_simp [s0] 
  linear_combination (norm:=ring) H

theorem actual_hot_optical_green_first_jet {a:ℝ} (ha:0≤a) (hot:a<3):
    Tendsto (fun s=>(opticalGreen a ha hot s+(gamma a:ℂ))/s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 (-(1-(gamma a:ℂ))^2)):=by
  have E:=((actual_hot_incoherent_closed ha hot) 0 (by simp [closedRight])).tendsto.neg
  rw [actual_hot_incoherent_value ha hot] at E
  apply (E.mono_left (nhdsWithin_mono _ inter_subset_left)).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  have s0:s≠0:=by simpa using S.2
  rw [actual_hot_incoherent_exact ha hot S.1]
  field_simp [s0] <;>ring

lemma incoherent_enthalpy_ratio {a:ℝ} (ha:0≤a):
    (1-(gamma a:ℂ))^2=((3-(a:ℂ))/(3*(1+(a:ℂ))))^2:=by
  have p:(1+(a:ℂ))≠0:=by exact_mod_cast (show (1+a:ℝ)≠0 by positivity)
  unfold gamma
  push_cast
  field_simp [p]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
