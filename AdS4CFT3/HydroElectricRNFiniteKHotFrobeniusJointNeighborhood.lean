import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusJointSeries
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

lemma frobJointDomain_mem_nhds {a cap:ℝ} (hot:a<3) {K c:ℝ}
    (C:frobGrowth a K c<cap):frobJointDomain a cap∈𝓝 ((K,c,(0:ℂ)):FrobParameter):=by
  have T:Continuous (fun p:FrobParameter=>‖p.2.2‖):=continuous_snd.snd.norm
  have U:Continuous (fun p:FrobParameter=>frobGrowth a p.1 p.2.1):=by
    unfold frobGrowth frobQ₁ frobQ₂ frobQ₃ hotV₀ hotV₁ hotV₂
    fun_prop
  have Kp:=frob_kappa_pos hot
  let p₀:FrobParameter:=(K,c,0)
  have V:‖p₀.2.2‖<hotKappa a/4:=by change ‖(0:ℂ)‖<hotKappa a/4;rw [norm_zero];positivity
  have W:∀ᶠ p in 𝓝 p₀,‖p.2.2‖<hotKappa a/4:=
    (T.tendsto p₀).eventually (Iio_mem_nhds V)
  have Z:∀ᶠ p in 𝓝 ((K,c,(0:ℂ)):FrobParameter),frobGrowth a p.1 p.2.1<cap:=
    (U.tendsto p₀).eventually (Iio_mem_nhds C)
  filter_upwards [W,Z] with p W Z
  exact ⟨W.le,Z.le⟩

theorem frob_fixed_match_joint_continuousAt {a cap K c:ℝ} (hot:a<3)
    (C:frobGrowth a K c<cap) (H x:ℂ) (X:‖x‖≤frobJointRadius cap):
    ContinuousAt (fun p:FrobParameter=>frobField a p.1 p.2.1 p.2.2 H x) (K,c,0)∧
    ContinuousAt (fun p:FrobParameter=>frobFirst a p.1 p.2.1 p.2.2 H x) (K,c,0):=by
  have M:MapsTo (fun p:FrobParameter=>(p,x)) (frobJointDomain a cap) (frobJointFieldDomain a cap):=
    fun p P=>⟨P,X⟩
  have D:frobJointDomain a cap∈𝓝 ((K,c,(0:ℂ)):FrobParameter):=frobJointDomain_mem_nhds hot C
  have C0:Continuous (fun p:FrobParameter=>(p,x)):=continuous_id.prodMk continuous_const
  constructor
  · exact ((frob_joint_field_continuous hot H).comp C0.continuousOn M).continuousAt D
  · exact ((frob_joint_first_continuous hot H).comp C0.continuousOn M).continuousAt D

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
