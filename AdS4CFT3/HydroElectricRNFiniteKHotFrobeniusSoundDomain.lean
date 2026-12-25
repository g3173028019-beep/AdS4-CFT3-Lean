import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundAxialScale
/-!
# Genuine acoustic attenuation disk stays inside the common physical neighborhood
For any fixed leading acoustic ell and bounded d disk,
p=(ε²,c₊(ε²),ε(ell+d ε)) approaches the same threshold
uniformly. This explicitly establishes existence and
holomorphic dependence on the entire closed complex
attenuation disk before locating an actual mode.
-/
noncomputable section
set_option maxHeartbeats 140000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

lemma sound_physical_disk_eventual {a:ℝ} (ha:0≤a)
    {A:Set FrobParameter} (AN:A∈𝓝 (shearBase a)) (ell c:ℂ) (r:ℝ):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∀d∈closedBall c r,
      shearPhysicalP a (ε^2) (soundContinuedFrequency ε ell d)∈A:=by
  obtain ⟨δ,δ0,D⟩:=Metric.mem_nhds_iff.mp AN
  have EL:Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have KL:Tendsto (fun ε:ℝ=>ε^2) (𝓝[>] 0) (𝓝 0):=by
    simpa only [zero_pow (by norm_num:2≠0)] using EL.pow 2
  have R:Tendsto (fun ε:ℝ=>rootP a (ε^2)) (𝓝[>] 0) (𝓝 (c0 a)):=by
    simpa only [Function.comp_def,rootP_zero ha] using ((rootP_cont a).tendsto 0).comp KL
  let M:=‖c‖+|r|+1
  let B:=‖ell‖+M
  have M0:0<M:=by dsimp [M];positivity
  have B0:0<B:=by dsimp [B];positivity
  have E:∀ᶠ ε:ℝ in 𝓝[>] 0,dist ε 0<min 1 (δ/B):=
    EL.eventually (ball_mem_nhds 0 (lt_min zero_lt_one (div_pos δ0 B0)))
  filter_upwards [E,KL.eventually (ball_mem_nhds 0 δ0),R.eventually (ball_mem_nhds _ δ0)] with ε E K0 R0
  intro d Hd
  apply D
  change dist (shearPhysicalP a (ε^2) (soundContinuedFrequency ε ell d)) (shearBase a)<δ
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
  change dist (ε^2) 0<δ∧dist (rootP a (ε^2)) (c0 a)<δ∧dist (soundContinuedFrequency ε ell d) 0<δ
  refine ⟨K0,R0,?_⟩
  have E1:‖ε‖<1∧‖ε‖<δ/B:=by simpa only [dist_zero_right,lt_min_iff] using E
  have HD:‖d-c‖≤r:=by simpa only [mem_closedBall,dist_eq_norm] using Hd
  have BM:‖d‖≤M:=by
    have T:=norm_le_norm_add_norm_sub c d
    rw [norm_sub_rev c d] at T
    dsimp [M];linarith [le_abs_self r]
  have Z:‖ell+d*(ε:ℂ)‖≤B:=by
    apply (norm_add_le _ _).trans
    unfold B
    rw [norm_mul,Complex.norm_real]
    gcongr
    exact (mul_le_mul BM E1.1.le (norm_nonneg _) M0.le).trans_eq (mul_one _)
  rw [dist_zero_right,soundContinuedFrequency,norm_mul,Complex.norm_real]
  exact (mul_le_mul_of_nonneg_left Z (norm_nonneg _)).trans_lt ((lt_div_iff₀ B0).mp E1.2)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
