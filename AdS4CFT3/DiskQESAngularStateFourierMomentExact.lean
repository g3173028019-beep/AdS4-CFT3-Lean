import AdS4CFT3.DiskQESAngularMeasuredStateFourierUniform

/-!
# Exact measured real Fourier moments of a uniformly convergent state height
The canonical state height uses a genuine normalized mean
m/(2π) and the positive real cosine/sine pairs with
normalization 1/π. Exact full-circle phase orthogonality
computes the measured test moments of finite partial
heights. The true uniform height limit then preserves
these actual integrals on every angular ray. This is
the concrete uniqueness bridge between the reconstructed
continuous state height and its actual measured weak L²
representative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_state_pair_test_moment (k q : ℕ) (K : 0<k) (v w : ℝ→ℝ) (t β : ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),physicalPhasePairGraph k v w t φ*cos ((q:ℝ)*φ+β))=
      if k=q then v t*cos (0-β)+w t*cos ((0-π/2)-β) else 0 := by
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  have C:Continuous (fun φ:ℝ=>cos ((k:ℝ)*φ+0)*cos ((q:ℝ)*φ+β)):=by fun_prop
  have S:Continuous (fun φ:ℝ=>cos ((k:ℝ)*φ+(0-π/2))*cos ((q:ℝ)*φ+β)):=by fun_prop
  have E:(fun φ:ℝ=>physicalPhasePairGraph k v w t φ*cos ((q:ℝ)*φ+β))=
      fun φ=>(1/π)*(v t*(cos ((k:ℝ)*φ+0)*cos ((q:ℝ)*φ+β))+
        w t*(cos ((k:ℝ)*φ+(0-π/2))*cos ((q:ℝ)*φ+β))) := by
    funext φ
    unfold physicalPhasePairGraph scalePhysicalGraph sumPhysicalGraph singlePhaseModeGraph
    ring
  rw [E,intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((C.const_mul _).intervalIntegrable _ _)
    ((S.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    phased_cosine_product,phased_cosine_product]
  unfold phasedCosineFactor
  by_cases E0:k=q
  · simp only [if_pos E0,if_neg K.ne']
    field_simp [pi_ne_zero] <;>ring
  · simp only [if_neg E0]
    ring

theorem actual_state_mean_test_moment (m : ℝ→ℝ) (t : ℝ) (q : ℕ) (β : ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),m t/(2*π)*cos ((q:ℝ)*φ+β))=
      if q=0 then m t*cos β else 0 := by
  rw [integral_const_mul,←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  have E:=phased_integer_cosine_mean (q:ℤ) β
  push_cast at E
  by_cases Q:q=0
  · subst q
    simp only [Nat.cast_zero,zero_mul,zero_add,if_true] at E ⊢
    rw [E]
    field_simp [pi_ne_zero] <;>ring
  · rw [if_neg (by exact_mod_cast Q : (q:ℤ)≠0)] at E
    rw [E,if_neg Q,mul_zero]

theorem actual_state_partial_test_moment (m : ℝ→ℝ) (v w : ℕ+→ℝ→ℝ) (s : Finset ℕ+) (t : ℝ)
    (q : ℕ) (β : ℝ):
    weakPointwiseCosMoment (measuredGraphHeight (actualFinitePhaseReconstruction (fun t _=>m t/(2*π)) s
      (fun k=>k.val) v w)) q β t=
      (if q=0 then m t*cos β else 0)+
      ∑k∈s,if k.val=q then v k t*cos (0-β)+w k t*cos ((0-π/2)-β) else 0 := by
  unfold weakPointwiseCosMoment measuredGraphHeight actualFinitePhaseReconstruction
  let μ:=fullCircleVolume
  let a:=fun φ:ℝ=>m t/(2*π)*cos ((q:ℝ)*φ+β)
  let b:=fun k:ℕ+=>fun φ:ℝ=>physicalPhasePairGraph k.val (v k) (w k) t φ*cos ((q:ℝ)*φ+β)
  have E:(fun φ=>(m t/(2*π)+∑k∈s,physicalPhasePairGraph ((fun k:ℕ+=>k.val) k) (v k) (w k) t φ)*cos ((q:ℝ)*φ+β))=
      fun φ=>a φ+∑k∈s,b k φ:=by
    funext φ
    unfold a b
    rw [add_mul,Finset.sum_mul]
  rw [E]
  have AI:Integrable a μ:=((show Continuous a by unfold a;fun_prop).intervalIntegrable 0 (2*π)).1
  have BI:∀k∈s,Integrable (b k) μ:=by
    intro k K
    have C:Continuous (b k):=by
      unfold b physicalPhasePairGraph scalePhysicalGraph sumPhysicalGraph singlePhaseModeGraph
      fun_prop
    exact (C.intervalIntegrable 0 (2*π)).1
  change (∫φ,a φ+∑k∈s,b k φ ∂μ)=_
  rw [integral_add AI (integrable_finsetSum s BI),integral_finsetSum s BI]
  unfold a b μ fullCircleVolume
  rw [actual_state_mean_test_moment]
  congr 1
  apply Finset.sum_congr rfl
  intro k K
  exact actual_state_pair_test_moment k.val q k.pos (v k) (w k) t β

theorem actual_uniform_height_cos_test_limit {m : ℝ→ℝ} {v w : ℕ+→ℝ→ℝ}
    (U : TendstoUniformlyOn (fun s:Finset ℕ+=>measuredGraphHeight (actualFinitePhaseReconstruction (fun t _=>m t/(2*π)) s
      (fun k=>k.val) v w)) (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w) atTop infinitePhysicalChart)
    (H : Measurable (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w))
    {D : ℝ} (D0 : 0≤D)
    (B : ∀t∈Icc (0:ℝ) 1,∀φ,|actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w (t,φ)|≤D*t*sqrt t)
    (t : ℝ) (T : t∈Icc (0:ℝ) 1) (q : ℕ) (β : ℝ):
    Tendsto (fun s:Finset ℕ+=>weakPointwiseCosMoment
      (measuredGraphHeight (actualFinitePhaseReconstruction (fun t _=>m t/(2*π)) s (fun k=>k.val) v w)) q β t) atTop
      (𝓝 (weakPointwiseCosMoment (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w) q β t)) := by
  let h:=actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w
  let h0:=fun s:Finset ℕ+=>measuredGraphHeight (actualFinitePhaseReconstruction (fun t _=>m t/(2*π)) s (fun k=>k.val) v w)
  let μ:=fullCircleVolume
  let c:=fun φ:ℝ=>cos ((q:ℝ)*φ+β)
  have C:Continuous c:=by unfold c;fun_prop
  have I:Integrable (fun φ=>h (t,φ)*c φ) μ:=by
    have M:Measurable (fun φ=>h (t,φ)):=H.comp (measurable_const.prodMk measurable_id)
    apply (integrable_const (D*t*sqrt t)).mono' ((M.mul C.measurable).aestronglyMeasurable)
    exact ae_of_all _ fun φ=>by
      change ‖h (t,φ)*c φ‖≤D*t*sqrt t
      rw [norm_mul,Real.norm_eq_abs (h (t,φ)),Real.norm_eq_abs (c φ)]
      exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa only [mul_one] using B t T φ)
  have J:∀s:Finset ℕ+,Integrable (fun φ=>h0 s (t,φ)*c φ) μ:=by
    intro s
    have C0:Continuous (fun φ=>h0 s (t,φ)*c φ):=by
      change Continuous (fun φ:ℝ=>(m t/(2*π)+∑k∈s,1/π*(v k t*cos ((k.val:ℝ)*φ+0)+w k t*cos ((k.val:ℝ)*φ+(0-π/2))))*c φ)
      apply Continuous.mul _ C
      apply continuous_const.add
      apply continuous_finsetSum
      intro k K
      fun_prop
    exact (C0.intervalIntegrable 0 (2*π)).1
  rw [Metric.tendsto_nhds]
  intro ε E
  let δ:=ε/(2*π+1)
  have δ0:0<δ:=div_pos E (by positivity)
  have E0:δ*(2*π)<ε:=by dsimp [δ];rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0<2*π+1)];nlinarith only [E]
  rw [Metric.tendstoUniformlyOn_iff] at U
  filter_upwards [U δ δ0] with s L
  change dist (∫φ,h0 s (t,φ)*c φ ∂μ) (∫φ,h (t,φ)*c φ ∂μ)<ε
  rw [dist_eq_norm,←integral_sub (J s) I]
  have A:(∫φ,‖h0 s (t,φ)*c φ-h (t,φ)*c φ‖ ∂μ)≤∫φ,(δ:ℝ) ∂μ:=by
    apply integral_mono ((J s).sub I).norm (integrable_const δ)
    intro φ
    have Z:=L (t,φ) ⟨T,mem_univ _⟩
    rw [dist_comm,dist_eq_norm] at Z
    have K:‖(h0 s (t,φ)-h (t,φ))*c φ‖≤‖h0 s (t,φ)-h (t,φ)‖:=by
      rw [norm_mul,Real.norm_eq_abs (c φ)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg (h0 s (t,φ)-h (t,φ)))
    change ‖h0 s (t,φ)*c φ-h (t,φ)*c φ‖≤δ
    rw [←sub_mul]
    exact K.trans Z.le
  rw [integral_const,smul_eq_mul,show μ.real univ=2*π from full_circle_real_mass] at A
  exact ((norm_integral_le_integral_norm _).trans A).trans_lt (by simpa only [mul_comm] using E0)

#print axioms actual_uniform_height_cos_test_limit
end AdS4CFT3.DiskQES.Angular
