import AdS4CFT3.DiskQESAngularLocalStateModalACResponse

/-!
# Global actual C¹ state modal representatives and genuine local flux primitive
The locally constructed true measured state response
representatives agree wherever their windows overlap:
continuous functions equal a.e. on an open interval
coincide there. A countable physical window exhaustion
therefore gives a single actual C¹ radial mode on (0,1)
with the measured weak height and slope globally.
Its shifted-free flux has the true integral derivative
relation on every compact radial subinterval, even for
an arbitrary L² physical state force.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem local_state_modal_representatives_agree {q : ℕ} {F f g v w : ℝ→ℝ} {r s a b : ℝ}
    (V : LocalStatePhysicalMode q F f g r s v) (W : LocalStatePhysicalMode q F f g a b w):
    EqOn v w (Ioo (max r a) (min s b)) := by
  let K:=Ioo (max r a) (min s b)
  have X:K⊆Ioo r s:=fun t T=>⟨(le_max_left _ _).trans_lt T.1,T.2.trans_le (min_le_left _ _)⟩
  have Y:K⊆Ioo a b:=fun t T=>⟨(le_max_right _ _).trans_lt T.1,T.2.trans_le (min_le_right _ _)⟩
  have A:v=ᵐ[volume.restrict K] f:=ae_mono (Measure.restrict_mono X le_rfl) V.measured
  have B:w=ᵐ[volume.restrict K] f:=ae_mono (Measure.restrict_mono Y le_rfl) W.measured
  exact Measure.eqOn_open_of_ae_eq (A.trans B.symm) isOpen_Ioo
    (V.continuous.mono (X.trans Ioo_subset_Icc_self)) (W.continuous.mono (Y.trans Ioo_subset_Icc_self))

theorem physical_modal_window_covers_interval {r s : ℝ} (R : 0<r) (RS : r≤s) (S : s<1):
    ∃k:ℕ,Icc r s⊆Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k) := by
  have A:0<min r (1-s):=lt_min R (sub_pos.mpr S)
  obtain ⟨k,K⟩:=exists_nat_one_div_lt A
  have L:physicalModalWindowLower k≤1/((k:ℝ)+1):=by
    unfold physicalModalWindowLower
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have B:=L.trans_lt K
  refine ⟨k,?_⟩
  intro t T
  refine ⟨(B.trans_le (min_le_left _ _)).trans_le T.1,?_⟩
  unfold physicalModalWindowUpper
  linarith only [B.trans_le (min_le_right _ _),T.2]

structure GlobalStatePhysicalMode (q : ℕ) (F f g v : ℝ→ℝ) : Prop where
  measured : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f
  derivative : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g
  C1 : ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v t ∧ ContinuousAt (deriv v) t
  fluxInterval : ∀r s,0 < r → r ≤ s → s < 1 →
    radialWeight s*deriv v s-radialWeight r*deriv v r=
      ∫t in r..s,(q:ℝ)^2*angularWeight t*v t-F t

theorem actual_global_state_mode_glue (q : ℕ) (F f g : ℝ→ℝ)
    (L : ∀k:ℕ,∃v:ℝ→ℝ,LocalStatePhysicalMode q F f g (physicalModalWindowLower k) (physicalModalWindowUpper k) v)
    (FI : ∀r s,0 < r → r ≤ s → s < 1 →IntervalIntegrable F volume r s):
    ∃u:ℝ→ℝ,GlobalStatePhysicalMode q F f g u := by
  classical
  let v:=fun k=>Classical.choose (L k)
  have V:∀k,LocalStatePhysicalMode q F f g (physicalModalWindowLower k) (physicalModalWindowUpper k) (v k):=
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
    exact local_state_modal_representatives_agree (V j) (V k) ⟨max_lt J.1 T.1,lt_min J.2 T.2⟩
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
  refine ⟨u,⟨?_,?_,UC,?_⟩⟩
  · have K:∀k,∀ᵐt ∂volume,t∈Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)→v k t=f t:=
      fun k=>(ae_restrict_iff' measurableSet_Ioo).mp (V k).measured
    have A:∀ᵐt ∂volume,∀k,t∈Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)→v k t=f t:=
      ae_all_iff.2 K
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [A] with t X T
    obtain ⟨k,K⟩:=physical_modal_window_covers T
    exact (U0 k K).trans (X k K)
  · have K:∀k,∀ᵐt ∂volume,t∈Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)→deriv (v k) t=g t:=
      fun k=>(ae_restrict_iff' measurableSet_Ioo).mp (V k).derivative
    have A:∀ᵐt ∂volume,∀k,t∈Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)→deriv (v k) t=g t:=
      ae_all_iff.2 K
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [A] with t X T
    obtain ⟨k,K⟩:=physical_modal_window_covers T
    exact (U1 k K).trans (X k K)
  · intro r s R RS S
    obtain ⟨k,K⟩:=physical_modal_window_covers_interval R RS S
    let a:=physicalModalWindowLower k
    let b:=physicalModalWindowUpper k
    have A:=physical_modal_window_contract k
    have K0:r∈Ioo a b:=K ⟨le_rfl,RS⟩
    have K1:s∈Ioo a b:=K ⟨RS,le_rfl⟩
    obtain ⟨c,J⟩:=(V k).fluxPrimitive
    let F0:=fun t=>(q:ℝ)^2*angularWeight t*v k t-F t
    have WC:ContinuousOn angularWeight (Icc a b):=fun t T=>(jacobi_angular_weight_d
      ⟨A.1.trans_le T.1,T.2.trans_lt A.2.2⟩).continuousAt.continuousWithinAt
    have I:IntervalIntegrable F0 volume a b:=
      (((continuousOn_const.mul WC).mul (V k).continuous).intervalIntegrable_of_Icc A.2.1.le).sub
      (FI a b A.1 A.2.1.le A.2.2)
    rw [U1 k (K ⟨RS,le_rfl⟩),U1 k (K ⟨le_rfl,RS⟩),J s K1,J r K0]
    change c+(∫t in a..s,F0 t)-(c+∫t in a..r,F0 t)=_
    have E:(∫t in a..r,F0 t)+(∫t in r..s,F0 t)=∫t in a..s,F0 t:=
      intervalIntegral.integral_add_adjacent_intervals (I.mono_set (by rw [uIcc_of_le K0.1.le,uIcc_of_le A.2.1.le];exact Icc_subset_Icc_right K0.2.le))
        (I.mono_set (by rw [uIcc_of_le RS,uIcc_of_le A.2.1.le];exact Icc_subset_Icc K0.1.le K1.2.le))
    rw [←E]
    have EE:(∫t in r..s,F0 t)=∫t in r..s,(q:ℝ)^2*angularWeight t*u t-F t:=by
      apply intervalIntegral.integral_congr
      intro t T
      rw [uIcc_of_le RS] at T
      change (q:ℝ)^2*angularWeight t*v k t-F t=(q:ℝ)^2*angularWeight t*u t-F t
      rw [U0 k (K T)]
    rw [←EE]
    ring

#print axioms actual_global_state_mode_glue
end AdS4CFT3.DiskQES.Angular
