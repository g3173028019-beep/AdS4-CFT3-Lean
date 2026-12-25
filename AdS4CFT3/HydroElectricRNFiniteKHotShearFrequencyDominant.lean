import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroJoint
import AdS4CFT3.HydroElectricRNFiniteKHotShearFrequencyDominantCore
/-!
# Actual hot frequency-dominant axial branch

Supply exact common radial source, both actual derivatives
and all three true limiting moments to the scaling arithmetic.
No formal assumption about the relative rate of momentum
vanishing is used beyond K/s→0 on the causal side.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotJoint

theorem actual_hot_frequency_dominant_source {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (S:∀ᶠ i in l,s i∈closedRight) (SN:∀ᶠ i in l,s i≠0)
    (ratio:Tendsto (fun i=>(K i:ℂ)/s i) l (𝓝 0)):
    Tendsto (fun i=>sourceCurve a (K i) (rootP a (K i)) ha hot (s i)/s i) l (𝓝 1):=by
  let Y:=fun i=>jointPhysicalField a ha hot (plusParam a (K i) (s i))
  let M0:=fun i=>shearMoment 0 (Y i)
  let M1:=fun i=>shearMoment 1 (Y i)
  let M2:=fun i=>shearMoment 2 (Y i)
  let R:=fun i=>(rootP a (K i):ℂ)
  let U:=fun i=>sourceCurve a (K i) (rootP a (K i)) ha hot (s i)
  have A:Tendsto M0 l (𝓝 (1/2)):=by
    simpa only [M0,Y,Nat.cast_zero,zero_add] using joint_shear_moment_limit ha hot KL SL S 0
  have B:Tendsto M1 l (𝓝 (1/3)):=by
    simpa only [M1,Y,Nat.cast_one,show (1:ℂ)+2=3 by norm_num] using joint_shear_moment_limit ha hot KL SL S 1
  have C:Tendsto M2 l (𝓝 (1/4)):=by
    simpa only [M2,Y,Nat.cast_ofNat,show (2:ℂ)+2=4 by norm_num] using joint_shear_moment_limit ha hot KL SL S 2
  have r:Tendsto R l (𝓝 (c0 a:ℂ)):=by
    have rp:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=
      ((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha] at rp
    exact (Complex.continuous_ofReal.tendsto _).comp rp
  have RN:∀ᶠ i in l,R i≠0:=by
    filter_upwards [KP] with i I
    exact ofReal_ne_zero.mpr (lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha I.le).2.1).ne'
  have E:∀ᶠ i in l,U i=2*s i*(1-M0 i)+(K i:ℂ)*M1 i-
      (4*(a:ℂ)*(K i:ℂ)/R i)*M2 i:=by
    filter_upwards [KP,S] with i I Si
    have d:((rootP a (K i)-c0 a:ℝ):ℂ)=4*(a:ℂ)*(K i:ℂ)/(rootP a (K i):ℂ):=by
      exact_mod_cast rootP_displacement_exact ha I.le
    have H:U i=2*s i*(1-M0 i)+(K i:ℂ)*M1 i-
      ((rootP a (K i)-c0 a:ℝ):ℂ)*M2 i:=actual_joint_shear_source_identity ha hot Si (K:=K i)
    rw [d] at H
    exact H
  exact frequency_dominant_source_of_moments ha SN RN ratio A B C r E

theorem actual_hot_frequency_dominant_green {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (S:∀ᶠ i in l,s i∈closedRight) (SN:∀ᶠ i in l,s i≠0)
    (ratio:Tendsto (fun i=>(K i:ℂ)/s i) l (𝓝 0)):
    Tendsto (fun i=>s i*greenCurve a (K i) (rootP a (K i)) ha hot (s i)) l (𝓝 1):=by
  let U:=fun i=>sourceCurve a (K i) (rootP a (K i)) ha hot (s i)
  let D:=fun i=>slopeCurve a (K i) (rootP a (K i)) ha hot (s i)
  have A:Tendsto (fun i=>U i/s i) l (𝓝 1):=
    actual_hot_frequency_dominant_source ha hot KL SL KP S SN ratio
  have B:Tendsto D l (𝓝 1):=joint_shear_slope_limit ha hot KL SL S
  have UN:∀ᶠ i in l,U i≠0:=by
    filter_upwards [KP,S] with i Ki Si
    exact curve_nonzero ha hot Ki (roots ha Ki.le).1 Si
  exact frequency_dominant_green_of_source SL SN UN A B

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
