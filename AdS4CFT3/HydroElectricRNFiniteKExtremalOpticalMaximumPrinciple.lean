import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialHigherRegular
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# Comparison principle for the genuine extremal Euclidean optical ODE

For real r>0 the regular equation has degenerating principal
coefficient f at u=1 and a positive potential 12u². The
correct future-horizon endpoint inequality uses the actual
ingoing slope, not an independently imposed Dirichlet value.
A positive maximum is impossible both inside and at the
horizon. The proof uses ordinary actual derivative signs.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma actual_left_deriv_at_max_nonneg {F:ℝ→ℝ} {d:ℝ}
    (M:IsMaxOn F (Icc 0 1) 1) (D:HasDerivWithinAt F d (Iic 1) 1):
    0≤d:=by
  have T:=(hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Iio : (1:ℝ)∉Iio 1)).mp
    (D.mono Iio_subset_Iic_self)
  apply ge_of_tendsto T
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
  have H:F x≤F 1:=M ⟨X.1.le,X.2.le⟩
  change 0≤slope F 1 x
  rw [slope_def_module,smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr X.2.le)) (sub_nonpos.mpr H)

lemma actual_second_nonpos_at_max {F D:ℝ→ℝ} {d2 u:ℝ}
    (U:u∈Ioo 0 1) (M:IsMaxOn F (Icc 0 1) u)
    (C:ContinuousOn F (Icc 0 1)) (P:∀v∈Ioo (0:ℝ) 1,HasDerivAt F (D v) v)
    (Q:HasDerivAt D d2 u):d2≤0:=by
  have d0:D u=0:=(M.isLocalMax (Icc_mem_nhds U.1 U.2)).hasDerivAt_eq_zero (P u U)
  by_contra n
  have z:0<d2:=lt_of_not_ge n
  have T:=(hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : u∉Ioi u)).mp Q.hasDerivWithinAt
  have E:∀ᶠ v in 𝓝[>]u,0<D v:=by
    filter_upwards [T.eventually (Ioi_mem_nhds z),self_mem_nhdsWithin] with v V H
    change 0<slope D u v at V
    rw [slope_def_module,smul_eq_mul,d0,sub_zero] at V
    exact pos_of_mul_pos_right V (inv_nonneg.mpr (sub_nonneg.mpr (show u<v from H).le))
  obtain ⟨v,v0,V⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  let t:ℝ:=(u+min v 1)/2
  have h0:u<t:=by dsimp [t];linarith [lt_min v0 U.2]
  have h1:t<v:=by dsimp [t];linarith [min_le_left v (1:ℝ),lt_min v0 U.2]
  have h2:t<1:=by dsimp [t];linarith [min_le_right v (1:ℝ),lt_min v0 U.2]
  have W:StrictMonoOn F (Icc u t):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact C.mono (fun x X=>⟨U.1.le.trans X.1,X.2.trans h2.le⟩)
    · intro x X
      rw [interior_Icc] at X
      rw [(P x ⟨U.1.trans X.1,X.2.trans h2⟩).deriv]
      exact V ⟨X.1,X.2.trans h1⟩
  have q:F u<F t:=W ⟨le_rfl,h0.le⟩ ⟨h0.le,le_rfl⟩ h0
  exact (not_lt_of_ge (M ⟨U.1.le.trans h0.le,h2.le⟩)) q

def euclideanOpticalOp (r:ℝ) (F D Z:ℝ→ℝ) (u:ℝ):ℝ:=
  f 3 u*Z u+(fp 3 u-2*r)*D u-12*u^2*F u

theorem extremal_optical_comparison {r:ℝ} (r0:0<r)
    {F D Z:ℝ→ℝ} (C:ContinuousOn F (Icc 0 1))
    (P:∀u∈Ioo (0:ℝ) 1,HasDerivAt F (D u) u)
    (Q:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u)
    (T:HasDerivWithinAt F (D 1) (Iic 1) 1)
    (UV:F 0≤0) (IR:2*r*D 1+12*F 1≤0)
    (E:∀u∈Ioo (0:ℝ) 1,0≤euclideanOpticalOp r F D Z u):
    ∀u∈Icc (0:ℝ) 1,F u≤0:=by
  obtain ⟨m,M,H⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) C
  have h:F m≤0:=by
    by_contra n
    have pos:0<F m:=lt_of_not_ge n
    rcases M.1.eq_or_lt with h|h
    · subst m;exact (not_le_of_gt pos) UV
    rcases M.2.eq_or_lt with h'|h'
    · subst m
      have d:=actual_left_deriv_at_max_nonneg H T
      nlinarith [mul_nonneg (by positivity:0≤2*r) d]
    · have U:m∈Ioo (0:ℝ) 1:=⟨h,h'⟩
      have d0:D m=0:=(H.isLocalMax (Icc_mem_nhds U.1 U.2)).hasDerivAt_eq_zero (P m U)
      have z:=actual_second_nonpos_at_max U H C P (Q m U)
      have e:=E m U
      unfold euclideanOpticalOp at e
      rw [d0,mul_zero,add_zero] at e
      have fz:=mul_nonpos_of_nonneg_of_nonpos (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).le z
      have pz:=mul_pos (show 0<12*m^2 by positivity [U.1]) pos
      linarith
  intro u U
  exact (H U).trans h

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
