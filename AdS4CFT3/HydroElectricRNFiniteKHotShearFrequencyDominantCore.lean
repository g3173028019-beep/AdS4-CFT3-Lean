import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroScaleCore
/-!
# Frequency-dominant actual shear scaling arithmetic

When K/s→0, the same true Wronskian implies source/s→1
and hence s G₊→1. This is the distinct sound-frequency
scaling regime, and is not obtained by inserting an
unbounded frequency ratio into a fixed-ratio theorem.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro

theorem frequency_dominant_source_of_moments {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a)
    {K:ι→ℝ} {s R U M0 M1 M2:ι→ℂ}
    (SN:∀ᶠ i in l,s i≠0) (RN:∀ᶠ i in l,R i≠0)
    (ratio:Tendsto (fun i=>(K i:ℂ)/s i) l (𝓝 0))
    (A:Tendsto M0 l (𝓝 (1/2)))
    (B:Tendsto M1 l (𝓝 (1/3)))
    (C:Tendsto M2 l (𝓝 (1/4)))
    (r:Tendsto R l (𝓝 (c0 a:ℂ)))
    (eq:∀ᶠ i in l,U i=2*s i*(1-M0 i)+(K i:ℂ)*M1 i-
      (4*(a:ℂ)*(K i:ℂ)/R i)*M2 i):
    Tendsto (fun i=>U i/s i) l (𝓝 1):=by
  have c0nz:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have D:Tendsto (fun i=>4*(a:ℂ)/R i) l (𝓝 (4*(a:ℂ)/(c0 a:ℂ))):=
    tendsto_const_nhds.div r c0nz
  have A':Tendsto (fun i=>1-M0 i) l (𝓝 (1-(1:ℂ)/2)):=tendsto_const_nhds.sub A
  have T: Tendsto (fun i=>2*(1-M0 i)+((K i:ℂ)/s i)*(M1 i-
    (4*(a:ℂ)/R i)*M2 i)) l (𝓝 (2*(1-(1:ℂ)/2)+0*(1/3-(4*(a:ℂ)/(c0 a:ℂ))*(1/4)))):=
    (A'.const_mul 2).add (ratio.mul (B.sub (D.mul C)))
  have H:2*(1-(1:ℂ)/2)+0*(1/3-(4*(a:ℂ)/(c0 a:ℂ))*(1/4))=1:=by ring
  rw [H] at T
  apply T.congr'
  filter_upwards [SN,RN,eq] with i Si Ri Ei
  rw [Ei]
  field_simp [Si,Ri] <;>ring

lemma frequency_dominant_green_of_source {ι:Type*} {l:Filter ι} {s U D:ι→ℂ}
    (SL:Tendsto s l (𝓝 0)) (SN:∀ᶠ i in l,s i≠0) (UN:∀ᶠ i in l,U i≠0)
    (A:Tendsto (fun i=>U i/s i) l (𝓝 1))
    (B:Tendsto D l (𝓝 1)):
    Tendsto (fun i=>s i*(D i/U i-s i)) l (𝓝 1):=by
  have T:Tendsto (fun i=>D i/(U i/s i)-s i*s i) l (𝓝 1):=by
    simpa only [div_one,zero_mul,sub_zero,Pi.div_apply,Pi.mul_apply] using
      (B.div A one_ne_zero).sub (SL.mul SL)
  apply T.congr'
  filter_upwards [SN,UN] with i si ui
  field_simp [si,ui] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
