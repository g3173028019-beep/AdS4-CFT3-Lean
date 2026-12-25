import AdS4CFT3.HydroElectricRNFiniteKThroatOpticalBound
import AdS4CFT3.HydroElectricRNFiniteKThroatUniform
/-!
# Absolute optical phase limit from the true AdS₄ boundary

On every positive compact R interval scaled inverse lapses
converge uniformly. The actual depth from the AdS₄ boundary is
compared all the way to a large fixed L; the remaining infinite
throat tail is bounded by 1/L on both sides. This fixes the
Schwarzschild ingoing phase without a free normalization.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
open ThroatHypergeom

lemma inverse_uniform {κ r L:ℝ} (H:0<κ) (r0:0<r) (rL:r≤L)
    {η:ℝ} (η0:0<η):
    ∃δ>0,∀ε,0<ε→ε<δ→ε≤epsCap κ L→∀R∈Icc r L,
      |1/throatMetric ε κ R-1/F2 κ R|≤η:=by
  have L0:=r0.trans_le rL
  let S:Set (ℝ×ℝ):=Icc 0 (epsCap κ L) ×ˢ Icc r L
  let J:=fun e:ℝ×ℝ=>1/throatMetric e.1 κ e.2
  have HC:IsCompact S:=isCompact_Icc.prod isCompact_Icc
  have F:Continuous (fun e:ℝ×ℝ=>throatMetric e.1 κ e.2):=by unfold throatMetric;fun_prop
  have N:∀e∈S,throatMetric e.1 κ e.2≠0:=by
    intro e E
    have T:e∈rect κ L:=⟨E.1,⟨r0.le.trans E.2.1,E.2.2⟩⟩
    rw [(scaled_factor e.1 κ e.2).1]
    exact mul_ne_zero (r0.trans_le E.2.1).ne'
      ((div_pos H (by norm_num)).trans_le (uniform_G H L0 T)).ne'
  have JC:ContinuousOn J S:=continuousOn_const.div F.continuousOn N
  have U:=HC.uniformContinuousOn_of_continuous JC
  obtain ⟨δ,δ0,D⟩:=Metric.uniformContinuousOn_iff.mp U η η0
  refine ⟨δ,δ0,?_⟩
  intro ε E d cap R X
  have p:(ε,R)∈S:=⟨⟨E.le,cap⟩,X⟩
  have q:((0:ℝ),R)∈S:=⟨⟨le_rfl,(cap_pos H L0).le⟩,X⟩
  have Z:dist (ε,R) (0,R)<δ:=by simpa [dist_prod_same_right,Real.dist_eq,abs_of_pos E] using d
  have t:=D (ε,R) p (0,R) q Z
  have eq:throatMetric 0 κ R=F2 κ R:=by unfold throatMetric F2;ring
  simpa [J,Real.dist_eq,eq] using t.le

theorem actual_optical_limit {κ r T:ℝ} (H:0<κ) (r0:0<r) (rT:r≤T)
    {η:ℝ} (η0:0<η):
    ∃δ>0,∀ε,0<ε→ε<δ→∀A:ε*κ≤3,∀R∈Icc r T,
      |scaledDepth ε κ R-refDepth κ R|<η:=by
  let L:=T+4/η+1
  have LT:T<L:=by dsimp [L];linarith [div_pos (show 0<(4:ℝ) by norm_num) η0]
  have rL:=rT.trans LT.le
  have L0:=r0.trans_le rL
  have T0:=r0.trans_le rT
  have tail:2/L<η/2:=by
    apply (div_lt_iff₀ L0).mpr
    have ht:0<η*T:=mul_pos η0 T0
    dsimp [L]
    have e:η*(4/η)=4:=by field_simp [η0.ne']
    nlinarith only [e,ht,η0]
  let σ:=η/(2*(L+1))
  have σ0:0<σ:=by positivity
  obtain ⟨δ,δ0,D⟩:=inverse_uniform H r0 rL σ0
  refine ⟨min δ (epsCap κ L),lt_min δ0 (cap_pos H L0),?_⟩
  intro ε E εd A R X
  have cap:ε≤epsCap κ L:=εd.le.trans (min_le_right _ _)
  have C:=cap_bounds H L0 cap
  have U:=D ε E (εd.trans_le (min_le_left _ _)) cap
  let Q:=fun x=>scaledDepth ε κ x-refDepth κ x
  have QD:∀x∈Icc r L,HasDerivAt Q (-1/throatMetric ε κ x+1/F2 κ x) x:=by
    intro x X
    have x0:=r0.trans_le X.1
    have x1:ε*x≤1:=(mul_le_mul_of_nonneg_left X.2 E.le).trans C.2
    apply ((scaled_depthD E H A x0 x1).fun_sub (ref_depthD H x0)).congr_deriv
    ring
  have Qbound:∀x∈Icc r L,‖deriv Q x‖≤σ:=by
    intro x X
    rw [(QD x X).deriv,Real.norm_eq_abs,show -1/throatMetric ε κ x+1/F2 κ x=-(1/throatMetric ε κ x-1/F2 κ x) by ring,abs_neg]
    exact U x X
  have d:=Convex.norm_image_sub_le_of_norm_deriv_le (fun x X=>(QD x X).differentiableAt)
    Qbound (convex_Icc r L) (show L∈Icc r L from ⟨rL,le_rfl⟩)
      (show R∈Icc r L from ⟨X.1,X.2.trans LT.le⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (X.2.trans LT.le))] at d
  have dd:|Q R-Q L|≤σ*L:=by
    have h:=mul_le_mul_of_nonneg_left (show -(R-L)≤L by linarith [X.1,r0]) σ0.le
    exact d.trans h
  have qL:|Q L|≤2/L:=by
    have hot0:=scaled_depth_nonneg E H A L0 C.2
    have hot1:=scaled_depth_tail E H A L0 C.2
    have cold:=ref_depth_tail H L0
    unfold Q
    rw [abs_sub_comm]
    calc |refDepth κ L-scaledDepth ε κ L|≤|refDepth κ L|+|scaledDepth ε κ L|:=abs_sub _ _
      _≤2/L:=by rw [abs_of_nonneg cold.1,abs_of_nonneg hot0,show (2:ℝ)/L=1/L+1/L by ring];exact add_le_add cold.2 hot1
  have near:σ*L<η/2:=by
    dsimp [σ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity:0<2*(L+1))).mpr
    nlinarith
  change |Q R|<η
  calc |Q R|=|(Q R-Q L)+Q L|:=by congr 1;ring
    _≤|Q R-Q L|+|Q L|:=abs_add_le _ _
    _≤σ*L+2/L:=add_le_add dd qL
    _<η:=by linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
