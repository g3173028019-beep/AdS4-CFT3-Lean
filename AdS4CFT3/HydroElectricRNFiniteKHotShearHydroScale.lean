import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroJoint
import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroScaleCore
/-!
# Actual hot RN shear diffusion scaling on the closed causal side

For K→0⁺ with s/K→ell (Re ell≥0), the true horizon-unit
source obeys source/K→ell+D where D=1/[3(1+a)], while
its true UV slope tends to one. Hence K G₊ tends to the
hydrodynamic propagator 1/(ell+D). This is a joint
nonperturbative causal-side limit, not yet an analytic
continuation to a lower-half-plane quasinormal pole.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotJoint

theorem actual_hot_shear_scaled_source {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (S:∀ᶠ i in l,s i∈closedRight)
    (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell)):
    Tendsto (fun i=>sourceCurve a (K i) (rootP a (K i)) ha hot (s i)/(K i:ℂ)) l
      (𝓝 (ell+(shearD a:ℂ))):=by
  let Y:=fun i=>jointPhysicalField a ha hot (plusParam a (K i) (s i))
  let M0:=fun i=>shearMoment 0 (Y i)
  let M1:=fun i=>shearMoment 1 (Y i)
  let M2:=fun i=>shearMoment 2 (Y i)
  let R:=fun i=>(rootP a (K i):ℂ)
  let U:=fun i=>sourceCurve a (K i) (rootP a (K i)) ha hot (s i)
  have A:Tendsto M0 l (𝓝 (1/((0:ℂ)+2))):=joint_shear_moment_limit ha hot KL SL S 0
  have B:Tendsto M1 l (𝓝 (1/((1:ℂ)+2))):=joint_shear_moment_limit ha hot KL SL S 1
  have C:Tendsto M2 l (𝓝 (1/((2:ℂ)+2))):=joint_shear_moment_limit ha hot KL SL S 2
  have r:Tendsto R l (𝓝 (c0 a:ℂ)):=by
    have rp:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=
      ((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha] at rp
    exact (Complex.continuous_ofReal.tendsto _).comp rp
  have RN:∀ᶠ i in l,R i≠0:=by
    filter_upwards [KP] with i I
    exact ofReal_ne_zero.mpr (lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha I.le).2.1).ne'
  have EQ:∀ᶠ i in l,U i=2*s i*(1-M0 i)+(K i:ℂ)*M1 i-
      (4*(a:ℂ)*(K i:ℂ)/R i)*M2 i:=by
    filter_upwards [KP,S] with i I Si
    have d:((rootP a (K i)-c0 a:ℝ):ℂ)=4*(a:ℂ)*(K i:ℂ)/R i:=by
      change ((rootP a (K i)-c0 a:ℝ):ℂ)=4*(a:ℂ)*(K i:ℂ)/(rootP a (K i):ℂ)
      exact_mod_cast rootP_displacement_exact ha I.le
    have E:U i=2*s i*(1-M0 i)+(K i:ℂ)*M1 i-
        ((rootP a (K i)-c0 a:ℝ):ℂ)*M2 i:=actual_joint_shear_source_identity ha hot Si (K:=K i)
    rw [d] at E
    exact E
  exact shear_scaled_source_of_moments ha KP RN ratio A B C r EQ

lemma shear_scale_denom_nonzero {a:ℝ} (ha:0≤a) {ell:ℂ} (L:ell∈closedRight):
    ell+(shearD a:ℂ)≠0:=by
  intro z
  have E:=congrArg Complex.re z
  simp only [add_re,ofReal_re,zero_re] at E
  change 0≤ell.re at L
  linarith [shearD_pos ha]

theorem actual_hot_shear_scaled_green {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (S:∀ᶠ i in l,s i∈closedRight)
    (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell)) (Lc:ell∈closedRight):
    Tendsto (fun i=>(K i:ℂ)*greenCurve a (K i) (rootP a (K i)) ha hot (s i)) l
      (𝓝 (1/(ell+(shearD a:ℂ)))):=by
  let U:=fun i=>sourceCurve a (K i) (rootP a (K i)) ha hot (s i)
  let D:=fun i=>slopeCurve a (K i) (rootP a (K i)) ha hot (s i)
  have A:Tendsto (fun i=>U i/(K i:ℂ)) l (𝓝 (ell+(shearD a:ℂ))):=
    actual_hot_shear_scaled_source ha hot KL SL KP S ratio
  have B:Tendsto D l (𝓝 1):=joint_shear_slope_limit ha hot KL SL S
  have UN:∀ᶠ i in l,U i≠0:=by
    filter_upwards [KP,S] with i Ki Si
    exact curve_nonzero ha hot Ki (roots ha Ki.le).1 Si
  exact shear_scaled_green_of_source (shear_scale_denom_nonzero ha Lc) KL SL KP UN A B

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
