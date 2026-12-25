import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCommonMoments
import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroScaleCore
/-!
# Genuine noncausal continued shear source scaling
The Wronskian of the genuine jointly continued field with
the threshold radial solution u was established for every
complex s. Its three actual moments converge jointly here,
including through the causal axis. This proves the
affine source limit on arbitrary complex ratio paths.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

def shearPhysicalP (a K:ℝ) (s:ℂ):FrobParameter:=(K,rootP a K,s)
def shearContinuedU (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  shearJointSource a ha hot (shearPhysicalP a K s)
def shearContinuedC (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  shearJointCanonical a ha hot (shearPhysicalP a K s)

lemma shear_physical_p_tendsto {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a)
    {K:ι→ℝ} {s:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0)):
    Tendsto (fun i=>shearPhysicalP a (K i) (s i)) l (𝓝 (shearBase a)):=by
  have R:Tendsto (fun i=>rootP a (K i)) l (𝓝 (c0 a)):=by
    simpa only [Function.comp_def,rootP_zero ha] using ((rootP_cont a).tendsto 0).comp KL
  exact KL.prodMk_nhds (R.prodMk_nhds SL)

theorem actual_continued_shear_source_scaling {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0≤a) (hot:a<3) {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (KP:∀ᶠ i in l,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell)):
    Tendsto (fun i=>shearContinuedU a (K i) ha hot (s i)/(K i:ℂ)) l (𝓝 (ell+(shearD a:ℂ))):=by
  let p:=fun i=>shearPhysicalP a (K i) (s i)
  let M:=fun n i=>shearMoment n (shearJointY a ha hot (p i))
  have P:Tendsto p l (𝓝 (shearBase a)):=shear_physical_p_tendsto ha KL SL
  have PD:∀ᶠ i in l,p i∈shearJointDomain a ha hot:=P.eventually (shearJointDomain_mem_nhds ha hot)
  have R:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=
    (Complex.continuous_ofReal.tendsto _).comp (by
      simpa only [Function.comp_def,rootP_zero ha] using ((rootP_cont a).tendsto 0).comp KL)
  have RN:∀ᶠ i in l,(rootP a (K i):ℂ)≠0:=by
    filter_upwards [KP] with i h
    exact ofReal_ne_zero.mpr ((lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha h.le).2.1).ne')
  have ML:∀ n:ℕ,Tendsto (M n) l (𝓝 (1/((n:ℂ)+2))):=
    fun n=>(shear_joint_actual_moment_limit ha hot n).comp P
  apply shear_scaled_source_of_moments ha KP RN ratio (ML 0) (ML 1) (ML 2) R
  filter_upwards [KP,PD] with i Ki Pi
  obtain ⟨A,H,U,_⟩:=actual_shear_joint_regular ha hot Pi
  have E:=actual_hot_shear_source_Wronskian A H
  rw [U] at E
  change shearContinuedU a (K i) ha hot (s i)=2*s i*(1-M 0 i)+(K i:ℂ)*M 1 i-
    ((rootP a (K i)-c0 a:ℝ):ℂ)*M 2 i at E
  rw [rootP_displacement_exact ha Ki.le] at E
  push_cast at E
  exact E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
