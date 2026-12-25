import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonChart
/-!
# Negative-root common chart on bounded complex diffusion-ratio disks
When K→0+ the actual parameter p=(K,c₋(K),Kell)
approaches (0,0,0) uniformly on each bounded disk of ell.
This gives a common genuine unit-source photon family for
all points of the contour, including negative Re(ell).
-/
noncomputable section
set_option maxHeartbeats 130000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

lemma photon_physical_disk_eventual {a:ℝ} (ha:0≤a)
    {A:Set FrobParameter} (AN:A∈𝓝 photonBase) (c:ℂ) (r:ℝ):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∀ell∈closedBall c r,photonContinuedP a K (ell*(K:ℂ))∈A:=by
  obtain ⟨δ,δ0,D⟩:=Metric.mem_nhds_iff.mp AN
  have KL:Tendsto (fun K:ℝ=>K) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have R:Tendsto (rootM a) (𝓝[>] 0) (𝓝 0):=by
    simpa only [rootM_zero ha] using ((rootM_cont a).tendsto 0).mono_left nhdsWithin_le_nhds
  let M:=‖c‖+|r|+1
  have M0:0<M:=by dsimp [M];positivity
  have Z:∀ᶠ K:ℝ in 𝓝[>] 0,dist K 0 < min δ (δ/M):=
    KL.eventually (ball_mem_nhds 0 (lt_min δ0 (div_pos δ0 M0)))
  filter_upwards [Z,R.eventually (ball_mem_nhds _ δ0)] with K K0 R0
  intro ell EL
  apply D
  change dist (photonContinuedP a K (ell*(K:ℂ))) photonBase<δ
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
  change dist K 0<δ∧dist (rootM a K) 0<δ∧dist (ell*(K:ℂ)) 0<δ
  have Kδ:=lt_min_iff.mp K0
  refine ⟨Kδ.1,R0,?_⟩
  have EL':‖ell-c‖≤r:=by simpa only [mem_closedBall,dist_eq_norm] using EL
  have EB:‖ell‖≤M:=by
    dsimp [M]
    have T:=norm_le_norm_add_norm_sub c ell
    rw [norm_sub_rev] at T
    linarith [le_abs_self r]
  rw [dist_zero_right,norm_mul,Complex.norm_real]
  have KK:‖K‖<δ/M:=by simpa only [dist_zero_right] using Kδ.2
  have Q:‖K‖*M<δ:=(lt_div_iff₀ M0).mp KK
  exact (mul_le_mul_of_nonneg_right EB (norm_nonneg _)).trans_lt (by rwa [mul_comm])

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
