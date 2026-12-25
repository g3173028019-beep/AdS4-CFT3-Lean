import AdS4CFT3.DiskQESCovariantTemporalStrongMidpoint
import AdS4CFT3.DiskQESCovariantTemporalMeasuredLoss
import AdS4CFT3.DiskQESAngularWeakEnergyUnweightedRepresentatives
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # True closed spacelike temporal domain on the physical weak-gradient space

At a fixed spatial graph the feasible temporal weak vectors are
those whose actual measured covariant determinant is nonnegative
almost everywhere. The zero vector is feasible and the set is
midpoint-stable, by the exact two-component physical determinant.
Strong weighted L² convergence admits a common genuine a.e.
subsequence of the two physical unweighted representatives;
continuity of the determinant then proves closedness.
No pointwise smooth representative of arbitrary weak time
gradients is postulated.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def weakTemporalDeterminant (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  determinant x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
    (weakUnweightedR u x) (weakUnweightedA u x)

def weakTemporalSpacelikeDomain (h : ℝ→ℝ→ℝ) : Set DiskEnergyHilbert:=
  {u | ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h u x}

theorem weak_temporal_zero_feasible (h : ℝ→ℝ→ℝ):
    0∈weakTemporalSpacelikeDomain h := by
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h 0 x
  filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=diskMeasure),ae_actual_depth] with x X T
  have E:(0:DiskGradientL2) x=0:=X
  unfold weakTemporalDeterminant weakUnweightedR weakUnweightedA
  change 0≤determinant x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
    ((0:DiskGradientL2) x/sqrt (radialWeight x.1)) ((0:DiskGradientL2) x/sqrt (angularWeight x.1))
  rw [E,zero_div,zero_div,static_limit]
  exact (spatial_gram_factor_pos T _ _).le

theorem weak_temporal_unweighted_midpoint (u v : DiskEnergyHilbert):
    weakUnweightedR ((1/2:ℝ) • (u+v))=ᵐ[diskMeasure]
      (fun x=>(weakUnweightedR u x+weakUnweightedR v x)/2) ∧
    weakUnweightedA ((1/2:ℝ) • (u+v))=ᵐ[diskMeasure]
      fun x=>(weakUnweightedA u x+weakUnweightedA v x)/2 := by
  constructor
  · filter_upwards [Lp.coeFn_smul (1/2:ℝ) (u 0+v 0),Lp.coeFn_add (u 0) (v 0)] with x A B
    unfold weakUnweightedR
    change (((1/2:ℝ) • (u 0+v 0):DiskGradientL2) x)/sqrt (radialWeight x.1)=_
    rw [A,Pi.smul_apply,B,Pi.add_apply,smul_eq_mul]
    ring
  · filter_upwards [Lp.coeFn_smul (1/2:ℝ) (u 1+v 1),Lp.coeFn_add (u 1) (v 1)] with x A B
    unfold weakUnweightedA
    change (((1/2:ℝ) • (u 1+v 1):DiskGradientL2) x)/sqrt (angularWeight x.1)=_
    rw [A,Pi.smul_apply,B,Pi.add_apply,smul_eq_mul]
    ring

theorem weak_temporal_unweighted_sub (u v : DiskEnergyHilbert):
    weakUnweightedR (u-v)=ᵐ[diskMeasure] (fun x=>weakUnweightedR u x-weakUnweightedR v x) ∧
    weakUnweightedA (u-v)=ᵐ[diskMeasure] fun x=>weakUnweightedA u x-weakUnweightedA v x := by
  constructor
  · filter_upwards [Lp.coeFn_sub (u 0) (v 0)] with x A
    unfold weakUnweightedR
    change ((u 0-v 0) x)/sqrt (radialWeight x.1)=_
    rw [A,Pi.sub_apply,sub_div]
  · filter_upwards [Lp.coeFn_sub (u 1) (v 1)] with x A
    unfold weakUnweightedA
    change ((u 1-v 1) x)/sqrt (angularWeight x.1)=_
    rw [A,Pi.sub_apply,sub_div]

theorem weak_temporal_spacelike_midpoint {h : ℝ→ℝ→ℝ} {u v : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h) (V : v∈weakTemporalSpacelikeDomain h):
    (1/2:ℝ) • (u+v)∈weakTemporalSpacelikeDomain h := by
  obtain ⟨R,A⟩:=weak_temporal_unweighted_midpoint u v
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h u x at U
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h v x at V
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h ((1/2:ℝ) • (u+v)) x
  filter_upwards [U,V,R,A,ae_actual_depth] with x X Y Z W T
  unfold weakTemporalDeterminant at X Y ⊢
  rw [Z,W,temporal_midpoint_determinant]
  exact add_nonneg (div_nonneg (add_nonneg X Y) (by norm_num))
    (div_nonneg (mul_nonneg (temporal_redshift_positive _).le (temporal_quadratic_nonneg T _ _ _ _)) (by norm_num))

theorem weak_temporal_unweighted_ae_subsequence {u : ℕ→DiskEnergyHilbert} {v : DiskEnergyHilbert}
    (L : Tendsto u atTop (𝓝 v)):
    ∃r:ℕ→ℕ,StrictMono r ∧
      ∀ᵐx ∂diskMeasure,
        Tendsto (fun n=>weakUnweightedR (u (r n)) x) atTop (𝓝 (weakUnweightedR v x)) ∧
        Tendsto (fun n=>weakUnweightedA (u (r n)) x) atTop (𝓝 (weakUnweightedA v x)) := by
  have A:Tendsto (fun n=>u n 0) atTop (𝓝 (v 0)):=
    (PiLp.continuous_apply 2 (fun _ : Fin 2=>DiskGradientL2) 0).continuousAt.tendsto.comp L
  have B:Tendsto (fun n=>u n 1) atTop (𝓝 (v 1)):=
    (PiLp.continuous_apply 2 (fun _ : Fin 2=>DiskGradientL2) 1).continuousAt.tendsto.comp L
  obtain ⟨s,S,S0⟩:=(tendstoInMeasure_of_tendsto_Lp A).exists_seq_tendsto_ae
  have B0:Tendsto (fun n=>u (s n) 1) atTop (𝓝 (v 1)):=B.comp S.tendsto_atTop
  obtain ⟨r,R,R0⟩:=(tendstoInMeasure_of_tendsto_Lp B0).exists_seq_tendsto_ae
  refine ⟨s ∘ r,S.comp R,?_⟩
  filter_upwards [S0,R0] with x X Y
  exact ⟨(X.comp R.tendsto_atTop).div_const _,Y.div_const _⟩

theorem weak_temporal_determinant_continuous_point (h : ℝ→ℝ→ℝ) (x : ℝ×ℝ):
    Continuous (fun v:ℝ×ℝ=>determinant x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x) v.1 v.2) := by
  unfold determinant K minor redshift
  fun_prop

theorem temporal_determinant_nonneg_of_component_limits (t h p q : ℝ)
    {r a : ℕ→ℝ} {R A : ℝ} (L : Tendsto r atTop (𝓝 R)) (M : Tendsto a atTop (𝓝 A))
    (N : ∀n,0≤determinant t h p q (r n) (a n)):
    0≤determinant t h p q R A := by
  have E:Tendsto (fun n=>K t (r n) (a n)) atTop (𝓝 (K t R A)):=by
    unfold K
    exact ((L.pow 2).const_mul (ang t)).add ((M.pow 2).div_const (ang t))
  have F:Tendsto (fun n=>minor p q (r n) (a n)) atTop (𝓝 (minor p q R A)):=by
    unfold minor
    exact (M.const_mul p).sub (L.const_mul q)
  have G:Tendsto (fun n=>determinant t h p q (r n) (a n)) atTop (𝓝 (determinant t h p q R A)):=by
    unfold determinant
    have C:Tendsto (fun _:ℕ=>1+K t p q) atTop (𝓝 (1+K t p q)):=tendsto_const_nhds
    exact (C.sub (E.const_mul (redshift h))).sub ((F.pow 2).const_mul (redshift h))
  exact ge_of_tendsto G (Eventually.of_forall N)

set_option maxHeartbeats 600000 in
theorem weak_temporal_spacelike_seq_limit (h : ℝ→ℝ→ℝ) {u : ℕ→DiskEnergyHilbert} {v : DiskEnergyHilbert}
    (U : ∀n,u n∈weakTemporalSpacelikeDomain h) (L : Tendsto u atTop (𝓝 v)):
    v∈weakTemporalSpacelikeDomain h := by
  obtain ⟨r,R,A⟩:=weak_temporal_unweighted_ae_subsequence L
  have P:∀ᵐx ∂diskMeasure,∀n,0≤weakTemporalDeterminant h (u (r n)) x:=
    ae_all_iff.mpr fun n=>U (r n)
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h v x
  filter_upwards [A,P] with x X Y
  unfold weakTemporalDeterminant at Y ⊢
  exact temporal_determinant_nonneg_of_component_limits x.1 (measuredGraphHeight h x)
    (measuredGraphR h x) (measuredGraphA h x) X.1 X.2 Y

theorem weak_temporal_spacelike_closed (h : ℝ→ℝ→ℝ):
    IsClosed (weakTemporalSpacelikeDomain h) := by
  rw [←closure_eq_iff_isClosed]
  apply subset_antisymm _ subset_closure
  intro v V
  obtain ⟨u,U,L⟩:=mem_closure_iff_seq_limit.mp V
  exact weak_temporal_spacelike_seq_limit h U L

#print axioms weak_temporal_spacelike_closed
end AdS4CFT3.DiskQES.Covariant
