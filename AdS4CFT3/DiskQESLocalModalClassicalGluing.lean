import AdS4CFT3.DiskQESAngularMixedResponseDispatch
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Genuine classical mode representatives glue on the open physical interval

A local classical representative of an actual weak Fourier
moment is unique wherever two such representatives are
continuous and almost everywhere equal to the same
measured scalar moment. Their overlap therefore agrees
pointwise by positivity of volume on nonempty open sets.
A countable exhaustion of the physical radial interval
glues them to one real interior C² representative,
retaining the actual strong Jacobi equation on all open
depths. This does not assert either endpoint or simultaneous
Fourier-series regularity of the original weak graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular

def physicalModalWindowLower (k : ℕ) : ℝ :=1/((k:ℝ)+3)
def physicalModalWindowUpper (k : ℕ) : ℝ :=1-physicalModalWindowLower k

theorem physical_modal_window_contract (k : ℕ):
    0<physicalModalWindowLower k ∧ physicalModalWindowLower k<physicalModalWindowUpper k ∧ physicalModalWindowUpper k<1 := by
  have P:0<physicalModalWindowLower k:=by unfold physicalModalWindowLower;positivity
  have L:physicalModalWindowLower k≤1/3:=by
    unfold physicalModalWindowLower
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Nat.cast_nonneg (α:=ℝ) k] : (3:ℝ)≤(k:ℝ)+3)
  unfold physicalModalWindowUpper
  exact ⟨P,by linarith only [L],by linarith only [P]⟩

theorem physical_modal_window_covers {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ∃k:ℕ,t∈Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k) := by
  have A:0<min t (1-t):=lt_min T.1 (sub_pos.mpr T.2)
  obtain ⟨k,K⟩:=exists_nat_one_div_lt A
  have L:physicalModalWindowLower k≤1/((k:ℝ)+1):=by
    unfold physicalModalWindowLower
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have B:=L.trans_lt K
  refine ⟨k,⟨B.trans_le (min_le_left _ _),?_⟩⟩
  unfold physicalModalWindowUpper
  linarith only [B.trans_le (min_le_right _ _)]

structure LocalPhysicalClassicalMode (q : ℕ) (F f g : ℝ→ℝ) (r s : ℝ) (v : ℝ→ℝ) : Prop where
  continuous : ContinuousOn v (Icc r s)
  measured : v=ᵐ[volume.restrict (Ioo r s)] f
  derivative : deriv v=ᵐ[volume.restrict (Ioo r s)] g
  equation : ∀t∈Ioo r s,DifferentiableAt ℝ v t ∧ DifferentiableAt ℝ (deriv v) t ∧
    HasDerivAt (fun x=>radialWeight x*deriv v x) ((q:ℝ)^2*angularWeight t*v t+F t) t

theorem local_modal_representatives_agree {q : ℕ} {F f g v w : ℝ→ℝ} {r s a b : ℝ}
    (V : LocalPhysicalClassicalMode q F f g r s v) (W : LocalPhysicalClassicalMode q F f g a b w):
    EqOn v w (Ioo (max r a) (min s b)) := by
  let K:=Ioo (max r a) (min s b)
  have X:K⊆Ioo r s:=fun t T=>⟨(le_max_left _ _).trans_lt T.1,T.2.trans_le (min_le_left _ _)⟩
  have Y:K⊆Ioo a b:=fun t T=>⟨(le_max_right _ _).trans_lt T.1,T.2.trans_le (min_le_right _ _)⟩
  have A:v=ᵐ[volume.restrict K] f:=ae_mono (Measure.restrict_mono X le_rfl) V.measured
  have B:w=ᵐ[volume.restrict K] f:=ae_mono (Measure.restrict_mono Y le_rfl) W.measured
  exact Measure.eqOn_open_of_ae_eq (A.trans B.symm) isOpen_Ioo
    (V.continuous.mono (X.trans Ioo_subset_Icc_self)) (W.continuous.mono (Y.trans Ioo_subset_Icc_self))

theorem actual_physical_modal_global_interior_glue (q : ℕ) (F f g : ℝ→ℝ)
    (L : ∀k:ℕ,∃v:ℝ→ℝ,LocalPhysicalClassicalMode q F f g (physicalModalWindowLower k) (physicalModalWindowUpper k) v):
    ∃u:ℝ→ℝ,MixedModeResponse q F u ∧ u=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f ∧
      deriv u=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g := by
  classical
  let v:=fun k=>Classical.choose (L k)
  have V:∀k,LocalPhysicalClassicalMode q F f g (physicalModalWindowLower k) (physicalModalWindowUpper k) (v k):=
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
    exact local_modal_representatives_agree (V j) (V k) ⟨max_lt J.1 T.1,lt_min J.2 T.2⟩
  have U1:∀k,EqOn (deriv u) (deriv (v k)) (Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k)):=by
    intro k t T
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact U0 k X
  have C2:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧
      HasDerivAt (fun x=>radialWeight x*deriv u x) ((q:ℝ)^2*angularWeight t*u t+F t) t:=by
    intro t T
    obtain ⟨k,K⟩:=physical_modal_window_covers T
    have E:= (V k).equation t K
    have J:u=ᶠ[𝓝 t] v k:=by filter_upwards [Ioo_mem_nhds K.1 K.2] with x X;exact U0 k X
    have D0:∀x∈Ioo (physicalModalWindowLower k) (physicalModalWindowUpper k),deriv u x=deriv (v k) x:=by
      intro x X
      exact U1 k X
    have JD:deriv u=ᶠ[𝓝 t] deriv (v k):=by filter_upwards [Ioo_mem_nhds K.1 K.2] with x X;exact D0 x X
    have JJ:(fun x=>radialWeight x*deriv u x)=ᶠ[𝓝 t] fun x=>radialWeight x*deriv (v k) x:=by
      filter_upwards [JD] with x X;rw [X]
    exact ⟨E.1.congr_of_eventuallyEq J,E.2.1.congr_of_eventuallyEq JD,by rw [U0 k K];exact E.2.2.congr_of_eventuallyEq JJ⟩
  refine ⟨u,⟨fun t T=>⟨(C2 t T).1,(C2 t T).2.1⟩,fun t T=>(C2 t T).2.2⟩,?_,?_⟩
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

#print axioms actual_physical_modal_global_interior_glue
end AdS4CFT3.DiskQES.Angular
