import AdS4CFT3.HydroElectricRNFiniteKHotJointParameterUV
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalGreen
/-!
# Actual regular photon master jointly approaches the hot static susceptibility

The axial negative root tends to zero as momentum vanishes.
Unlike the shear positive root its static source is nonzero.
The true joint Volterra boundary data thus divide continuously
at (K,s)=(0,0), yielding the known static optical canonical
value −γ. This separate regular branch is needed when the
physical transverse current mixes the two masters.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotJoint HomogeneousOptical HomogeneousStatic

lemma rootM_zero {a:ℝ} (ha:0≤a):rootM a 0=0:=by
  unfold rootM
  have C:0≤c0 a:=by unfold c0;linarith
  rw [mul_zero,add_zero,Real.sqrt_sq C,sub_self,zero_div]

lemma rootM_cont (a:ℝ):Continuous (rootM a):=by unfold rootM;fun_prop

def minusParam (a K:ℝ) (s:ℂ):Parameter:=(K,rootM a K,s)
def photonThreshold:Parameter:=(0,0,0)
def photonCap (a:ℝ):ℝ:=vCap a 0 0+1

lemma photon_threshold_mem (a:ℝ):photonThreshold∈domain a (photonCap a):=by
  constructor
  · change vCap a 0 0≤vCap a 0 0+1
    linarith
  · simp [photonThreshold,closedRight]

lemma minus_parameter_limit {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a)
    {K:ι→ℝ} {s:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight):
    Tendsto (fun i=>minusParam a (K i) (s i)) l
      (𝓝[domain a (photonCap a)] photonThreshold):=by
  have R:Tendsto (fun i=>rootM a (K i)) l (𝓝 0):=by
    simpa only [rootM_zero ha,Function.comp_def] using ((rootM_cont a).tendsto 0).comp KL
  have P:Tendsto (fun i=>minusParam a (K i) (s i)) l (𝓝 photonThreshold):=
    KL.prodMk_nhds (R.prodMk_nhds SL)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨P,?_⟩
  have C:Continuous (fun z:Parameter=>vCap a z.1 z.2.1):=by unfold vCap;fun_prop
  have T:=((C.tendsto photonThreshold).comp P).eventually
    (Iio_mem_nhds (show vCap a 0 0<photonCap a by unfold photonCap;linarith))
  filter_upwards [T,S] with i I Si
  exact ⟨I.le,Si⟩

theorem actual_hot_photon_joint_green {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight):
    Tendsto (fun i=>greenCurve a (K i) (rootM a (K i)) ha hot (s i)) l (𝓝 (-(gamma a:ℂ))):=by
  have P:=minus_parameter_limit ha KL SL S
  have D:=((joint_slope_continuous (M:=photonCap a) ha hot) photonThreshold (photon_threshold_mem a)).tendsto.comp P
  have Y:=((joint_source_continuous (M:=photonCap a) ha hot) photonThreshold (photon_threshold_mem a)).tendsto.comp P
  have N:jointSource a ha hot photonThreshold≠0:=optical_source_curve_ne ha hot (s:=0) (by simp [closedRight])
  have T: Tendsto (fun i=>greenCurve a (K i) (rootM a (K i)) ha hot (s i)) l
      (𝓝 (opticalGreen a ha hot 0)):=by
    have H: Tendsto (fun i=>greenCurve a (K i) (rootM a (K i)) ha hot (s i)) l
      (𝓝 (jointSlope a ha hot photonThreshold/jointSource a ha hot photonThreshold-0)) :=
      by simpa only [Function.comp_def,jointSlope,jointSource,minusParam,greenCurve,Pi.div_apply] using (D.div Y N).sub SL
    simpa only [opticalGreen,greenCurve,jointSlope,jointSource,photonThreshold] using H
  rw [actual_optical_green_static ha hot] at T
  exact T

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
