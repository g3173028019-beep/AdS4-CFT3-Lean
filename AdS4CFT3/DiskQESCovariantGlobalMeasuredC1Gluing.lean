import AdS4CFT3.DiskQESCovariantRadialJacobiModeLocalC1
import AdS4CFT3.DiskQESAngularGlobalStateModalACResponse

/-! # Pure measured C¹ gluing on the actual open radial chart

Local continuous representatives of the same measured
physical height agree on overlapping open strips.
Their genuine derivatives agree by locality. A countable
physical radial exhaustion thus yields a single true C¹
profile and its measured derivative on (0,1). This
abstracts only the gluing step, not any model-specific
scalar equation, and applies equally to the two coupled
normal modes of the Lorentzian Jacobi response.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

structure LocalMeasuredC1Mode (f g:ℝ→ℝ) (r s:ℝ) (v:ℝ→ℝ):Prop where
  continuous : ContinuousOn v (Icc r s)
  measured : v=ᵐ[volume.restrict (Ioo r s)] f
  derivative : deriv v=ᵐ[volume.restrict (Ioo r s)] g
  C1 : ∀t∈Ioo r s,DifferentiableAt ℝ v t ∧ ContinuousAt (deriv v) t

structure GlobalMeasuredC1Mode (f g v:ℝ→ℝ):Prop where
  measured : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f
  derivative : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g
  C1 : ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v t ∧ ContinuousAt (deriv v) t

theorem local_measured_C1_modes_agree {f g v w:ℝ→ℝ} {r s a b:ℝ}
    (V:LocalMeasuredC1Mode f g r s v) (W:LocalMeasuredC1Mode f g a b w):
    EqOn v w (Ioo (max r a) (min s b)):=by
  let K:=Ioo (max r a) (min s b)
  have X:K⊆Ioo r s:=fun t T=>⟨(le_max_left _ _).trans_lt T.1,T.2.trans_le (min_le_left _ _)⟩
  have Y:K⊆Ioo a b:=fun t T=>⟨(le_max_right _ _).trans_lt T.1,T.2.trans_le (min_le_right _ _)⟩
  have A:v=ᵐ[volume.restrict K] f:=ae_mono (Measure.restrict_mono X le_rfl) V.measured
  have B:w=ᵐ[volume.restrict K] f:=ae_mono (Measure.restrict_mono Y le_rfl) W.measured
  exact Measure.eqOn_open_of_ae_eq (A.trans B.symm) isOpen_Ioo
    (V.continuous.mono (X.trans Ioo_subset_Icc_self)) (W.continuous.mono (Y.trans Ioo_subset_Icc_self))

theorem global_measured_C1_mode_glue (f g:ℝ→ℝ)
    (L:∀k:ℕ,∃v:ℝ→ℝ,LocalMeasuredC1Mode f g (physicalModalWindowLower k) (physicalModalWindowUpper k) v):
    ∃v:ℝ→ℝ,GlobalMeasuredC1Mode f g v:=by
  classical
  let v:=fun k=>Classical.choose (L k)
  have V:∀k,LocalMeasuredC1Mode f g (physicalModalWindowLower k) (physicalModalWindowUpper k) (v k):=
    fun k=>Classical.choose_spec (L k)
  let u:=fun t=>if T:t∈Ioo (0:ℝ) 1 then v (Classical.choose (physical_modal_window_covers T)) t else 0
  have U0:∀k,EqOn u (v k) (Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)):=by
    intro k t T
    have C:=physical_modal_window_contract k
    have X:t∈Ioo (0:ℝ) 1:=⟨C.1.trans T.1,T.2.trans C.2.2⟩
    let j:=Classical.choose (physical_modal_window_covers X)
    have J:t∈Ioo (physicalModalWindowLower j) (physicalModalWindowUpper j):=
      Classical.choose_spec (physical_modal_window_covers X)
    unfold u
    rw [dif_pos X]
    exact local_measured_C1_modes_agree (V j) (V k) ⟨max_lt J.1 T.1,lt_min J.2 T.2⟩
  have U1:∀k,EqOn (deriv u) (deriv (v k)) (Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)):=by
    intro k t T
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact U0 k X
  have UC:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ u t ∧ ContinuousAt (deriv u) t:=by
    intro t T
    obtain ⟨k,K⟩:=physical_modal_window_covers T
    have E:=(V k).C1 t K
    have J:u=ᶠ[𝓝 t] v k:=by filter_upwards [Ioo_mem_nhds K.1 K.2] with x X;exact U0 k X
    have JD:deriv u=ᶠ[𝓝 t] deriv (v k):=by filter_upwards [Ioo_mem_nhds K.1 K.2] with x X;exact U1 k X
    exact ⟨E.1.congr_of_eventuallyEq J,E.2.congr_of_eventuallyEq JD⟩
  refine ⟨u,⟨?_,?_,UC⟩⟩
  · have K:∀k,∀ᵐt ∂volume,t∈Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)→v k t=f t:=
      fun k=>(ae_restrict_iff' measurableSet_Ioo).mp (V k).measured
    have A:∀ᵐt ∂volume,∀k,t∈Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)→v k t=f t:=ae_all_iff.2 K
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [A] with t X T
    obtain ⟨k,K⟩:=physical_modal_window_covers T
    exact (U0 k K).trans (X k K)
  · have K:∀k,∀ᵐt ∂volume,t∈Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)→deriv (v k) t=g t:=
      fun k=>(ae_restrict_iff' measurableSet_Ioo).mp (V k).derivative
    have A:∀ᵐt ∂volume,∀k,t∈Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)→deriv (v k) t=g t:=ae_all_iff.2 K
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [A] with t X T
    obtain ⟨k,K⟩:=physical_modal_window_covers T
    exact (U1 k K).trans (X k K)

#print axioms global_measured_C1_mode_glue
end AdS4CFT3.DiskQES.Covariant
