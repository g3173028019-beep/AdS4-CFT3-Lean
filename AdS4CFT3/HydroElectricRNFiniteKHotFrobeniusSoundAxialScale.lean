import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCanonicalGerm
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearScale
import AdS4CFT3.HydroElectricRNFiniteKHotShearFrequencyDominantCore
/-!
# Continued physical axial source on the acoustic, frequency-dominant scale
The genuinely continued horizon-unit solution has
U(s,K)/s→1 whenever K/s→0 and both variables collapse.
The exact Wronskian and true joint moments justify the limit
even on the damped side. In the sound scaling
s=ε(ell+d ε), K=ε², this yields U/ε→ell and C→1 for
arbitrary complex attenuation ratio d.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

theorem actual_continued_frequency_dominant_source {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0≤a) (hot:a<3) {K:ι→ℝ} {s:ι→ℂ}
    (KP:∀ᶠ i in l,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (SN:∀ᶠ i in l,s i≠0) (ratio:Tendsto (fun i=>(K i:ℂ)/s i) l (𝓝 0)):
    Tendsto (fun i=>shearContinuedU a (K i) ha hot (s i)/s i) l (𝓝 1):=by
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
  have A:Tendsto (M 0) l (𝓝 (1/2)):=by simpa using ML 0
  have B:Tendsto (M 1) l (𝓝 (1/3)):=by simpa only [Nat.cast_one,show (1:ℂ)+2=3 by norm_num] using ML 1
  have C:Tendsto (M 2) l (𝓝 (1/4)):=by simpa only [Nat.cast_ofNat,show (2:ℂ)+2=4 by norm_num] using ML 2
  apply frequency_dominant_source_of_moments ha SN RN ratio A B C R
  filter_upwards [KP,PD] with i Ki Pi
  obtain ⟨A,H,U,_⟩:=actual_shear_joint_regular ha hot Pi
  have E:=actual_hot_shear_source_Wronskian A H
  rw [U] at E
  change shearContinuedU a (K i) ha hot (s i)=2*s i*(1-M 0 i)+(K i:ℂ)*M 1 i-
    ((rootP a (K i)-c0 a:ℝ):ℂ)*M 2 i at E
  rw [rootP_displacement_exact ha Ki.le] at E
  push_cast at E
  exact E

def soundContinuedFrequency (ε:ℝ) (ell d:ℂ):ℂ:=(ε:ℂ)*(ell+d*(ε:ℂ))

theorem actual_continued_sound_axial_limits {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0≤a) (hot:a<3) {ε:ι→ℝ} (EP:∀ᶠ i in l,0<ε i) (EL:Tendsto ε l (𝓝 0))
    {ell d0:ℂ} (L:ell≠0) {d:ι→ℂ} (DL:Tendsto d l (𝓝 d0)):
    let K:=fun i=>ε i^2
    let s:=fun i=>soundContinuedFrequency (ε i) ell (d i)
    Tendsto (fun i=>shearContinuedU a (K i) ha hot (s i)/(ε i:ℂ)) l (𝓝 ell)∧
    Tendsto (fun i=>shearContinuedC a (K i) ha hot (s i)) l (𝓝 1):=by
  let K:=fun i=>ε i^2
  let s:=fun i=>soundContinuedFrequency (ε i) ell (d i)
  let Z:=fun i=>ell+d i*(ε i:ℂ)
  have EC:Tendsto (fun i=>(ε i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp EL
  have ZL:Tendsto Z l (𝓝 ell):=by
    simpa only [Z,mul_zero,add_zero] using (DL.mul EC).const_add ell
  have KL:Tendsto K l (𝓝 0):=by simpa only [K,zero_pow (by norm_num:2≠0)] using EL.pow 2
  have SL:Tendsto s l (𝓝 0):=by simpa only [s,Z,soundContinuedFrequency,zero_mul] using EC.mul ZL
  have KP:∀ᶠ i in l,0<K i:=EP.mono (fun i I=>sq_pos_of_pos I)
  have ZN:∀ᶠ i in l,Z i≠0:=ZL.eventually_ne L
  have SN:∀ᶠ i in l,s i≠0:=by
    filter_upwards [EP,ZN] with i E I
    exact mul_ne_zero (ofReal_ne_zero.mpr E.ne') I
  have Ratio:Tendsto (fun i=>(K i:ℂ)/s i) l (𝓝 0):=by
    have T:=EC.div ZL L
    simp only [zero_div] at T
    apply T.congr'
    filter_upwards [EP,ZN] with i E I
    have e:(ε i:ℂ)≠0:=ofReal_ne_zero.mpr E.ne'
    change (ε i:ℂ)/Z i=((ε i^2:ℝ):ℂ)/((ε i:ℂ)*Z i)
    push_cast
    field_simp [e,I]
  have U:=actual_continued_frequency_dominant_source ha hot KP KL SL SN Ratio
  have Q:Tendsto (fun i=>shearContinuedU a (K i) ha hot (s i)/(ε i:ℂ)) l (𝓝 ell):=by
    have T:=U.mul ZL
    simp only [one_mul] at T
    apply T.congr'
    filter_upwards [EP,ZN] with i E I
    have e:(ε i:ℂ)≠0:=ofReal_ne_zero.mpr E.ne'
    change shearContinuedU a (K i) ha hot (s i)/((ε i:ℂ)*Z i)*Z i=_
    field_simp [e,I]
  have P:=shear_physical_p_tendsto ha KL SL
  have C: Tendsto (fun i=>shearContinuedC a (K i) ha hot (s i)) l (𝓝 1):=by
    have T:=(shear_joint_canonical_continuousAt ha hot).tendsto.comp P
    simpa only [Function.comp_def,shearContinuedC,shear_joint_base_canonical ha hot] using T
  exact ⟨Q,C⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
