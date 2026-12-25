import AdS4CFT3.DiskQESAngularStateFourierMomentExact
import AdS4CFT3.DiskQESAngularMeasuredFourierUniqueness
import AdS4CFT3.DiskQESAngularUniformHeightL2Identification

/-!
# Uniform state Fourier reconstruction equals measured weak height
At each actual physical depth the genuine uniform Fourier
height has its exact positive cosine/sine and zero average
moments. The true continuum weak response has precisely
the same measured scalar moments almost everywhere, by
their derived modal representation. Actual L² Fourier
uniqueness therefore identifies the continuous full
state height with the true weak height, not a different
function sharing only an approximate energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_state_uniform_height_zero_moment {m : ℝ→ℝ} {v w : ℕ+→ℝ→ℝ}
    (U : TendstoUniformlyOn (fun s:Finset ℕ+=>measuredGraphHeight (actualFinitePhaseReconstruction (fun t _=>m t/(2*π)) s
      (fun k=>k.val) v w)) (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w) atTop infinitePhysicalChart)
    (H : Measurable (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w)) {D : ℝ} (D0 : 0≤D)
    (B : ∀t∈Icc (0:ℝ) 1,∀φ,|actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w (t,φ)|≤D*t*sqrt t)
    (t : ℝ) (T : t∈Icc (0:ℝ) 1) (β : ℝ):
    weakPointwiseCosMoment (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w) 0 β t=m t*cos β := by
  have L:=actual_uniform_height_cos_test_limit U H D0 B t T 0 β
  have L0:Tendsto (fun s:Finset ℕ+=>weakPointwiseCosMoment
      (measuredGraphHeight (actualFinitePhaseReconstruction (fun t _=>m t/(2*π)) s (fun k=>k.val) v w)) 0 β t)
      atTop (𝓝 (m t*cos β)):=by
    apply tendsto_const_nhds.congr
    intro s
    rw [actual_state_partial_test_moment]
    simp [fun k:ℕ+=>k.pos.ne']
  exact tendsto_nhds_unique L L0

theorem actual_state_uniform_height_positive_moments {m : ℝ→ℝ} {v w : ℕ+→ℝ→ℝ}
    (U : TendstoUniformlyOn (fun s:Finset ℕ+=>measuredGraphHeight (actualFinitePhaseReconstruction (fun t _=>m t/(2*π)) s
      (fun k=>k.val) v w)) (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w) atTop infinitePhysicalChart)
    (H : Measurable (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w)) {D : ℝ} (D0 : 0≤D)
    (B : ∀t∈Icc (0:ℝ) 1,∀φ,|actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w (t,φ)|≤D*t*sqrt t)
    (t : ℝ) (T : t∈Icc (0:ℝ) 1) (q : ℕ+) (β : ℝ):
    weakPointwiseCosMoment (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w) q.val β t=
      v q t*cos (0-β)+w q t*cos ((0-π/2)-β) := by
  classical
  have L:=actual_uniform_height_cos_test_limit U H D0 B t T q.val β
  have L0:Tendsto (fun s:Finset ℕ+=>weakPointwiseCosMoment
      (measuredGraphHeight (actualFinitePhaseReconstruction (fun t _=>m t/(2*π)) s (fun k=>k.val) v w)) q.val β t)
      atTop (𝓝 (v q t*cos (0-β)+w q t*cos ((0-π/2)-β))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({q}:Finset ℕ+)] with s S
    have Q:q∈s:=S (Finset.mem_singleton_self q)
    rw [actual_state_partial_test_moment,if_neg q.pos.ne',zero_add,Finset.sum_eq_single q]
    · simp
    · intro k K N
      have NK:k.val≠q.val:=fun E=>N (Subtype.ext E)
      exact if_neg NK
    · exact fun N=>False.elim (N Q)
  exact tendsto_nhds_unique L L0

theorem actual_state_uniform_height_identified {m : ℝ→ℝ} {v w : ℕ+→ℝ→ℝ} {z : DiskGradientL2}
    (U : TendstoUniformlyOn (fun s:Finset ℕ+=>measuredGraphHeight (actualFinitePhaseReconstruction (fun t _=>m t/(2*π)) s
      (fun k=>k.val) v w)) (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w) atTop infinitePhysicalChart)
    (H : Measurable (actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w)) {D : ℝ} (D0 : 0≤D)
    (B : ∀t∈Icc (0:ℝ) 1,∀φ,|actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w (t,φ)|≤D*t*sqrt t)
    (M : m=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z 0 0)
    (V : ∀q:ℕ+,v q=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z q.val 0)
    (W : ∀q:ℕ+,w q=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z q.val (0-π/2)):
    actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w=ᵐ[diskMeasure] z := by
  let h:=actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w
  have A:MemLp h 2 diskMeasure:=actual_uniform_height_chart_memLp H B
  let x:=A.toLp h
  have EQ:(x:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] h:=A.coeFn_toLp
  have L:∀q:ℕ,actualMeasuredModeL2 q 0 x=actualMeasuredModeL2 q 0 z ∧
      actualMeasuredModeL2 q (0-π/2) x=actualMeasuredModeL2 q (0-π/2) z:=by
    intro q
    have J0:weakPointwiseCosMoment x q 0=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment h q 0:=
      actual_cos_moment_ae_congr EQ q 0
    have J1:weakPointwiseCosMoment x q (0-π/2)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment h q (0-π/2):=
      actual_cos_moment_ae_congr EQ q (0-π/2)
    by_cases E:q=0
    · subst q
      constructor
      · apply Lp.ext
        filter_upwards [(actual_cos_moment_memLp (Lp.memLp x) 0 0).coeFn_toLp,
          (actual_cos_moment_memLp (Lp.memLp z) 0 0).coeFn_toLp,J0,M,
          ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t A B0 C E T
        unfold actualMeasuredModeL2
        rw [A,B0,C,actual_state_uniform_height_zero_moment U H D0 B t (Ioo_subset_Icc_self T) 0,cos_zero,mul_one,E]
      · apply Lp.ext
        filter_upwards [(actual_cos_moment_memLp (Lp.memLp x) 0 (0-π/2)).coeFn_toLp,
          (actual_cos_moment_memLp (Lp.memLp z) 0 (0-π/2)).coeFn_toLp,J1,
          ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t A B0 C T
        unfold actualMeasuredModeL2
        rw [A,B0,C,actual_state_uniform_height_zero_moment U H D0 B t (Ioo_subset_Icc_self T) (0-π/2)]
        simp [weakPointwiseCosMoment,cos_pi_div_two]
    · let n:ℕ+:=⟨q,Nat.pos_of_ne_zero E⟩
      have E0:n.val=q:=rfl
      constructor
      · apply Lp.ext
        filter_upwards [(actual_cos_moment_memLp (Lp.memLp x) q 0).coeFn_toLp,
          (actual_cos_moment_memLp (Lp.memLp z) q 0).coeFn_toLp,J0,V n,
          ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t A B0 C K T
        unfold actualMeasuredModeL2
        rw [A,B0,C,←E0,actual_state_uniform_height_positive_moments U H D0 B t (Ioo_subset_Icc_self T) n 0]
        simp [cos_pi_div_two,K]
      · apply Lp.ext
        filter_upwards [(actual_cos_moment_memLp (Lp.memLp x) q (0-π/2)).coeFn_toLp,
          (actual_cos_moment_memLp (Lp.memLp z) q (0-π/2)).coeFn_toLp,J1,W n,
          ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t A B0 C K T
        unfold actualMeasuredModeL2
        rw [A,B0,C,←E0,actual_state_uniform_height_positive_moments U H D0 B t (Ioo_subset_Icc_self T) n (0-π/2)]
        simp [cos_pi_div_two,K]
  have Z:=actual_real_phase_moment_height_unique x z L
  rw [←Z]
  exact EQ.symm

#print axioms actual_state_uniform_height_identified
end AdS4CFT3.DiskQES.Angular
