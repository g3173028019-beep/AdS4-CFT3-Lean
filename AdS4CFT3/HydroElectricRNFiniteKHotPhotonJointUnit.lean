import AdS4CFT3.HydroElectricRNFiniteKHotPhotonHydroJoint
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalMoment
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalWronskian
/-!
# Actual hot negative-root normalized field at the joint origin

Unlike the shear positive root, the photon root's UV source
remains nonzero at the joint hot threshold. Normalize the
same jointly selected Volterra field by its true source.
The resulting physical unit-source radial solution tends
pointwise to X=1−γu. Its norm has a common eventual bound,
so all bounded radial moments needed by the exact
momentum Wronskian converge on simultaneous paths.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HotJoint HotShearHydro HomogeneousStatic HomogeneousOptical

def photonUnit (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ) (u:ℝ):ℂ:=
  jointPhysicalField a ha hot (minusParam a K s) u/jointSource a ha hot (minusParam a K s)

lemma photonUnit_eq_actual {a K:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ} (S:s∈closedRight):
    photonUnit a K ha hot s=unitField (K:=K) (c:=rootM a K) ha hot S:=by
  let z:=minusParam a K s
  have Z:z∈domain a (vCap a K (rootM a K)):=⟨le_rfl,S⟩
  funext u
  unfold photonUnit
  rw [joint_physical_field_actual ha hot Z]
  change incomingField (K:=K) (c:=rootM a K) ha hot S 1 u/sourceCurve a K (rootM a K) ha hot s=_
  rw [(actual_readouts (K:=K) (c:=rootM a K) ha hot S).1]
  unfold unitField
  ring

lemma photonUnit_at_joint_zero {a:ℝ} (ha:0≤a) (hot:a<3) {u:ℝ} (U:u∈Icc 0 1):
    jointPhysicalField a ha hot photonThreshold u/jointSource a ha hot photonThreshold=staticX a u:=by
  have E:jointPhysicalField a ha hot photonThreshold u/jointSource a ha hot photonThreshold=
      hotUnitField a ha hot 0 u:=rfl
  rw [E,staticX_eq]
  exact hotUnit_static_exact ha hot U

lemma photon_threshold_source_nonzero {a:ℝ} (ha:0≤a) (hot:a<3):
    jointSource a ha hot photonThreshold≠0:=optical_source_curve_ne ha hot (s:=0) (by simp [closedRight])

theorem photonUnit_joint_limit {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) {u:ℝ} (U:u∈Icc 0 1):
    Tendsto (fun i=>photonUnit a (K i) ha hot (s i) u) l (𝓝 (staticX a u)):=by
  have T:=minus_parameter_limit ha KL SL S
  have Y:=((joint_physical_field_continuous (M:=photonCap a) ha hot U) photonThreshold
    (photon_threshold_mem a)).tendsto.comp T
  have D:=((joint_source_continuous (M:=photonCap a) ha hot) photonThreshold
    (photon_threshold_mem a)).tendsto.comp T
  have Q:=Y.div D (photon_threshold_source_nonzero ha hot)
  rw [photonUnit_at_joint_zero ha hot U] at Q
  simpa only [Function.comp_def,Pi.div_def,photonUnit] using Q

lemma photonUnit_radialC {a K:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ} (S:s∈closedRight):
    Continuous (photonUnit a K ha hot s):=by
  let z:=minusParam a K s
  have Z:z∈domain a (vCap a K (rootM a K)):=⟨le_rfl,S⟩
  exact (joint_physical_field_radialC ha hot Z).div_const _

theorem photonUnit_eventual_bound {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight):
    ∃B:ℝ,0≤B∧∀ᶠ i in l,∀u∈Icc (0:ℝ) 1,‖photonUnit a (K i) ha hot (s i) u‖≤B:=by
  let z:=fun i=>minusParam a (K i) (s i)
  let d0:=jointSource a ha hot photonThreshold
  let d:=fun i=>jointSource a ha hot (z i)
  let C:=jointCap a (photonCap a) 1
  have T:=minus_parameter_limit ha KL SL S
  have D:Tendsto d l (𝓝 d0):=
    ((joint_source_continuous (M:=photonCap a) ha hot) photonThreshold (photon_threshold_mem a)).tendsto.comp T
  have dn:d0≠0:=photon_threshold_source_nonzero ha hot
  have dp:0<‖d0‖:=norm_pos_iff.mpr dn
  have DN:Tendsto (fun i=>‖d i‖) l (𝓝 ‖d0‖):=(continuous_norm.tendsto _).comp D
  have E:∀ᶠ i in l,‖d0‖/2<‖d i‖:=DN.eventually (Ioi_mem_nhds (by linarith))
  have P:∀ᶠ i in l,z i∈domain a (photonCap a):=T.eventually self_mem_nhdsWithin
  have C0:0≤C:=joint_cap_nonnegative a (photonCap a) 1
  have half:0<‖d0‖/2:=by positivity
  refine ⟨C/(‖d0‖/2),div_nonneg C0 half.le,?_⟩
  filter_upwards [E,P] with i I Zi
  intro u U
  have H:‖jointPhysicalField a ha hot (z i) u‖≤C:=joint_physical_field_bound ha hot Zi U
  change ‖jointPhysicalField a ha hot (z i) u/d i‖≤_
  rw [norm_div]
  exact (div_le_div_of_nonneg_right H (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left C0 half I.le)

theorem photonUnit_weighted_moment_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated] {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (F:ℝ→ℂ) (FC:Continuous F)
    {C:ℝ} (C0:0≤C) (Fcap:∀u∈Icc (0:ℝ) 1,‖F u‖≤C):
    Tendsto (fun i=>∫u in (0:ℝ)..1,F u*photonUnit a (K i) ha hot (s i) u) l
      (𝓝 (∫u in (0:ℝ)..1,F u*staticX a u)):=by
  obtain ⟨B,B0,H⟩:=photonUnit_eventual_bound ha hot KL SL S
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>C*B)
  · filter_upwards [S] with i Si
    exact (FC.mul (photonUnit_radialC ha hot Si)).aestronglyMeasurable
  · filter_upwards [H] with i I
    apply ae_of_all
    intro u U
    rw [uIoc_of_le zero_le_one] at U
    rw [norm_mul]
    exact mul_le_mul (Fcap u ⟨U.1.le,U.2⟩) (I u ⟨U.1.le,U.2⟩) (norm_nonneg _) C0
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro u U
    rw [uIoc_of_le zero_le_one] at U
    exact (photonUnit_joint_limit ha hot KL SL S ⟨U.1.le,U.2⟩).const_mul (F u)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
