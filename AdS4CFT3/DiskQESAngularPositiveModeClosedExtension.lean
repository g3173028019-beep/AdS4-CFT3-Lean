import AdS4CFT3.DiskQESAngularInfiniteCubicModeCompleteEndpoints

/-!
# True continuous global extension of a positive physical mode
A classical positive mode on (0,1) with both actual endpoint
traces zero has the canonical zero extension. Both endpoints
are genuine continuity points by one-sided filter limits;
outside the physical interval it is locally constant. On
the physical open interval its actual classical derivatives
and strong equation are unchanged. This closes the global
height/measurability interface required to regard actual
finite Fourier sums as genuine finite physical graphs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular

def closedPositiveMode (u : ℝ→ℝ) (t : ℝ) :=
  if t∈Ioo (0:ℝ) 1 then u t else 0

theorem closed_positive_mode_eq {u : ℝ→ℝ} {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    closedPositiveMode u t=u t := if_pos T

theorem closed_positive_mode_outside {u : ℝ→ℝ} {t : ℝ} (T : t∉Ioo (0:ℝ) 1):
    closedPositiveMode u t=0 := if_neg T

theorem closed_positive_mode_continuous {u : ℝ→ℝ}
    (U : radialC2 u) (L0 : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0))
    (L1 : Tendsto u (𝓝[<] (1:ℝ)) (𝓝 0)):
    Continuous (closedPositiveMode u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases T:t∈Ioo (0:ℝ) 1
  · apply ((U t T).1.continuousAt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact closed_positive_mode_eq X
  by_cases E:t=0
  · subst t
    rw [continuousAt_iff_continuous_left'_right']
    have Z:closedPositiveMode u 0=0:=closed_positive_mode_outside (by simp)
    constructor
    · change Tendsto (closedPositiveMode u) (𝓝[<] (0:ℝ)) (𝓝 (closedPositiveMode u 0))
      rw [Z]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x X
      exact (closed_positive_mode_outside (fun T=>not_lt_of_ge (le_of_lt (show x<0 from X)) T.1)).symm
    · change Tendsto (closedPositiveMode u) (𝓝[>] (0:ℝ)) (𝓝 (closedPositiveMode u 0))
      rw [Z]
      apply L0.congr'
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x X
      exact (closed_positive_mode_eq X).symm
  by_cases E1:t=1
  · subst t
    rw [continuousAt_iff_continuous_left'_right']
    have Z:closedPositiveMode u 1=0:=closed_positive_mode_outside (by simp)
    constructor
    · change Tendsto (closedPositiveMode u) (𝓝[<] (1:ℝ)) (𝓝 (closedPositiveMode u 1))
      rw [Z]
      apply L1.congr'
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x X
      exact (closed_positive_mode_eq X).symm
    · change Tendsto (closedPositiveMode u) (𝓝[>] (1:ℝ)) (𝓝 (closedPositiveMode u 1))
      rw [Z]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x X
      exact (closed_positive_mode_outside (fun T=>not_lt_of_ge (le_of_lt (show 1<x from X)) T.2)).symm
  have N:t∉Icc (0:ℝ) 1:=fun X=>T ⟨lt_of_le_of_ne X.1 (Ne.symm E),lt_of_le_of_ne X.2 E1⟩
  apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds N] with x X
  exact closed_positive_mode_outside (fun Y=>X (Ioo_subset_Icc_self Y))

theorem closed_positive_mode_deriv {u : ℝ→ℝ} {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    deriv (closedPositiveMode u) t=deriv u t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  exact closed_positive_mode_eq X

theorem closed_positive_mode_response {q : ℕ} {F u : ℝ→ℝ} (U : MixedModeResponse q F u):
    MixedModeResponse q F (closedPositiveMode u) := by
  have D:∀t∈Ioo (0:ℝ) 1,closedPositiveMode u=ᶠ[𝓝 t] u:=by
    intro t T
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact closed_positive_mode_eq X
  have E:∀t∈Ioo (0:ℝ) 1,deriv (closedPositiveMode u)=ᶠ[𝓝 t] deriv u:=by
    intro t T
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact closed_positive_mode_deriv X
  refine ⟨?_,?_⟩
  · intro t T
    exact ⟨(U.jets t T).1.congr_of_eventuallyEq (D t T),(U.jets t T).2.congr_of_eventuallyEq (E t T)⟩
  · intro t T
    rw [closed_positive_mode_eq T]
    apply (U.equation t T).congr_of_eventuallyEq
    filter_upwards [E t T] with x X
    rw [X]

#print axioms closed_positive_mode_continuous
#print axioms closed_positive_mode_response
end AdS4CFT3.DiskQES.Angular
