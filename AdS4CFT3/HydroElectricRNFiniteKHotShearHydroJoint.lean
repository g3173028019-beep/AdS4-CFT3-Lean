import AdS4CFT3.HydroElectricRNFiniteKHotJointParameterUV
import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroWronskian
/-!
# Genuine hot shear moment limits under simultaneous momentum/frequency collapse

For a fixed nonextremal planar RN state the positive root tends
to c₀ and its horizon-unit actual selected field tends to u even
when K and s go to zero together. Dominated convergence applies
to the three radial moments in the true source Wronskian.
The UV slope tends to one. This avoids dividing by the vanishing
source prematurely at the hydrodynamic corner.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotJoint

def plusParam (a K:ℝ) (s:ℂ):Parameter:=(K,rootP a K,s)
def plusThreshold (a:ℝ):Parameter:=(0,c0 a,0)
def thresholdCap (a:ℝ):ℝ:=vCap a 0 (c0 a)+1

lemma threshold_mem {a:ℝ}:plusThreshold a∈domain a (thresholdCap a):=by
  constructor
  · change vCap a 0 (c0 a)≤vCap a 0 (c0 a)+1
    linarith
  · simp [plusThreshold,closedRight]

lemma plus_parameter_limit {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a)
    {K:ι→ℝ} {s:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight):
    Tendsto (fun i=>plusParam a (K i) (s i)) l
      (𝓝[domain a (thresholdCap a)] (plusThreshold a)):=by
  have R:Tendsto (fun i=>rootP a (K i)) l (𝓝 (c0 a)):=by
    simpa only [rootP_zero ha,Function.comp_def] using ((rootP_cont a).tendsto 0).comp KL
  have P:Tendsto (fun i=>plusParam a (K i) (s i)) l (𝓝 (plusThreshold a)):=
    KL.prodMk_nhds (R.prodMk_nhds SL)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨P,?_⟩
  have C:Continuous (fun z:Parameter=>vCap a z.1 z.2.1):=by unfold vCap;fun_prop
  have T:=((C.tendsto (plusThreshold a)).comp P).eventually
    (Iio_mem_nhds (show vCap a 0 (c0 a)<thresholdCap a by unfold thresholdCap;linarith))
  filter_upwards [T,S] with i I Si
  exact ⟨I.le,Si⟩

lemma shear_moment_joint_C {a M:ℝ} (ha:0≤a) (hot:a<3) (n:ℕ):
    ContinuousOn (fun z=>shearMoment n (jointPhysicalField a ha hot z)) (domain a M):=by
  unfold shearMoment
  apply joint_integral_continuous (show (0:ℝ)≤1 by norm_num) (M:=jointCap a M 1)
  · intro z Z
    exact ((Complex.continuous_ofReal.pow n).mul (joint_physical_field_radialC ha hot Z)).measurable
  · intro u U
    exact (joint_physical_field_continuous ha hot ⟨U.1.le,U.2⟩).const_mul (ufield u^n)
  · intro z Z u U
    have h:=joint_physical_field_bound ha hot Z ⟨U.1.le,U.2⟩
    have n0:‖ufield u^n‖≤1:=by
      unfold ufield
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg U.1.le]
      exact pow_le_one₀ U.1.le U.2
    rw [norm_mul]
    exact (mul_le_mul n0 h (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma joint_threshold_field {a:ℝ} (ha:0≤a) (hot:a<3):
    EqOn (jointPhysicalField a ha hot (plusThreshold a)) ufield (Icc 0 1):=by
  rw [joint_physical_field_actual ha hot (threshold_mem (a:=a))]
  exact actual_hot_shear_static_field ha hot

lemma joint_threshold_moment {a:ℝ} (ha:0≤a) (hot:a<3) (n:ℕ):
    shearMoment n (jointPhysicalField a ha hot (plusThreshold a))=1/((n:ℂ)+2):=by
  rw [←static_shear_moment]
  unfold shearMoment
  apply intervalIntegral.integral_congr
  intro u U
  have U':u∈Icc (0:ℝ) 1:=by simpa [uIcc_of_le zero_le_one] using U
  change ufield u^n*jointPhysicalField a ha hot (plusThreshold a) u=ufield u^n*ufield u
  rw [joint_threshold_field ha hot U']

lemma joint_threshold_slope {a:ℝ} (ha:0≤a) (hot:a<3):
    jointSlope a ha hot (plusThreshold a)=1:=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have F:=actual_hot_shear_static_field ha hot
  obtain ⟨A,_,_⟩:=incoming_spec (K:=0) (c:=c0 a) ha hot S 1
  have D:=slope_eqOn A (static_radial_shear_regular a) F (show (0:ℝ)∈Icc 0 1 by norm_num)
  unfold jointSlope plusThreshold
  exact (actual_readouts (K:=0) (c:=c0 a) ha hot S).2.trans D

theorem joint_shear_moment_limit {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (n:ℕ):
    Tendsto (fun i=>shearMoment n (jointPhysicalField a ha hot (plusParam a (K i) (s i)))) l
      (𝓝 (1/((n:ℂ)+2))):=by
  have T:=((shear_moment_joint_C ha hot n) (plusThreshold a) threshold_mem).tendsto
  rw [joint_threshold_moment ha hot n] at T
  exact T.comp (plus_parameter_limit ha KL SL S)

theorem joint_shear_slope_limit {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight):
    Tendsto (fun i=>slopeCurve a (K i) (rootP a (K i)) ha hot (s i)) l (𝓝 1):=by
  have T:=((joint_slope_continuous (M:=thresholdCap a) ha hot) (plusThreshold a) (threshold_mem (a:=a))).tendsto
  rw [joint_threshold_slope ha hot] at T
  simpa only [Function.comp_def,jointSlope,plusParam] using T.comp (plus_parameter_limit ha KL SL S)

lemma actual_joint_shear_source_identity {a K:ℝ} (ha:0≤a) (hot:a<3)
    {s:ℂ} (S:s∈closedRight):
    let Y:=jointPhysicalField a ha hot (plusParam a K s)
    sourceCurve a K (rootP a K) ha hot s=
      2*s*(1-shearMoment 0 Y)+(K:ℂ)*shearMoment 1 Y-
        ((rootP a K-c0 a:ℝ):ℂ)*shearMoment 2 Y:=by
  let M:=vCap a K (rootP a K)
  have Z:plusParam a K s∈domain a M:=⟨le_rfl,S⟩
  rw [joint_physical_field_actual ha hot Z]
  obtain ⟨A,H,_⟩:=incoming_spec (K:=K) (c:=rootP a K) ha hot S 1
  rw [(actual_readouts ha hot S).1]
  exact actual_hot_shear_source_Wronskian A H

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
