import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCommonFamily
/-!
# No canonical numerator cancellation at the hot shear threshold
The same physical trajectory determines both the UV source
and canonical derivative. Its threshold field is u, so the
canonical value is exactly one. Joint continuity therefore
excludes a vanishing numerator throughout a neighborhood,
not merely on a chosen causal path.
-/
noncomputable section
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open HotShearHydro

theorem shear_joint_source_continuousAt {a:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousAt (shearJointSource a ha hot) (shearBase a):=by
  have A:=shear_joint_trajectory_continuousAt ha hot
  have B:=((ContinuousMap.evalCLM ℂ (⟨1,⟨(shear_match_lt_one hot).le,le_rfl⟩⟩:
    Icc (shearMatch a) (1:ℝ))).continuous.continuousAt).comp A
  exact continuousAt_pi.mp B 0

theorem shear_joint_canonical_continuousAt {a:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousAt (shearJointCanonical a ha hot) (shearBase a):=by
  have A:=shear_joint_trajectory_continuousAt ha hot
  have B:=((ContinuousMap.evalCLM ℂ (⟨1,⟨(shear_match_lt_one hot).le,le_rfl⟩⟩:
    Icc (shearMatch a) (1:ℝ))).continuous.continuousAt).comp A
  have D:=continuousAt_pi.mp B (1:Fin 5)
  have U:=shear_joint_source_continuousAt ha hot
  have S:ContinuousAt (fun p:FrobParameter=>p.2.2) (shearBase a):=continuous_snd.snd.continuousAt
  exact D.neg.sub (S.mul U)

theorem shear_joint_base_canonical {a:ℝ} (ha:0≤a) (hot:a<3):
    shearJointCanonical a ha hot (shearBase a)=1:=by
  have P:=mem_of_mem_nhds (shearJointDomain_mem_nhds ha hot)
  have A:=actual_shear_joint_regular ha hot P
  have B:=shear_joint_base_actual ha hot
  rw [←A.2.2.2]
  change canonical 0 (shearJointY a ha hot (shearBase a)) (shearJointD a ha hot (shearBase a))=1
  unfold canonical
  rw [B.2 (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
  simp

theorem shear_joint_canonical_nonzero_near {a:ℝ} (ha:0≤a) (hot:a<3):
    {p:FrobParameter|shearJointCanonical a ha hot p≠0}∈𝓝 (shearBase a):=by
  have C:=shear_joint_canonical_continuousAt ha hot
  have H:Tendsto (shearJointCanonical a ha hot) (𝓝 (shearBase a)) (𝓝 (1:ℂ)):=by
    simpa only [shear_joint_base_canonical ha hot] using C.tendsto
  exact H.eventually (isOpen_ne.mem_nhds (by norm_num))

theorem shear_joint_canonical_analytic {a:ℝ} (ha:0≤a) (hot:a<3) {K c:ℝ} {s₀:ℂ}
    (P:(K,c,s₀)∈shearJointDomain a ha hot):
    AnalyticAt ℂ (fun s=>shearJointCanonical a ha hot (K,c,s)) s₀:=by
  have I:IsUnit (1-shearJointT a ha hot (K,c,s₀)):=IsUnit.one_sub_of_norm_lt_one (x:=shearJointT a ha hot (K,c,s₀)) P.2.2
  have Q:=rnJointTrajectory_frequency_analytic ha hot (shear_match_pos hot) (shear_match_lt_one hot).le
    (shear_sigma_pos ha hot) (shear_match_lt_radius hot P.1) 1 P.2.1 I
  exact rnUVCanonical_analytic (shear_match_lt_one hot).le Q

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
