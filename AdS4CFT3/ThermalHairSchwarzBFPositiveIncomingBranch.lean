import AdS4CFT3.ThermalHairSchwarzBFRealWeylMonotonicity
import Mathlib.Topology.Order.Compact

/-!
# The physical positive horizon branch cannot acquire a radial node

Use the first zero of either master field or momentum on a compact
radial interval. On the preceding interval both derivatives are
nonnegative, so both entries are at least their original strictly
positive values. This excludes the first zero. The argument is
independent of an oscillation-counting assumption or a special choice
of the far endpoint.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealWeyl
open Set Filter Real
open scoped Topology

theorem no_first_zero {R lam z a : ℝ} {Y P : ℝ→ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) (warm : 6≤4*lam+9*R^2)
    (M : Mode R lam z Y P) (ra : R<a) (yp : 0<Y a) (pp : 0<P a) :
    ∀r≥a,0<Y r ∧ 0<P r:=by
  intro r ar;by_contra! n
  let K: Set ℝ:=Icc a r
  let Bad : Set ℝ:=K∩({t|Y t≤0}∪{t|P t≤0})
  have yc:ContinuousOn Y K:=fun t ht=>(M.y t (ra.trans_le ht.1)).continuousAt.continuousWithinAt
  have pc:ContinuousOn P K:=fun t ht=>(M.p t (ra.trans_le ht.1)).continuousAt.continuousWithinAt
  have compact:IsCompact Bad:=by
    have A:=yc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=(0:ℝ)))
    have B:=pc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=(0:ℝ)))
    apply isCompact_Icc.of_isClosed_subset
    · convert A.union B using 1;ext t;simp [Bad,K];tauto
    · exact inter_subset_left
  have nb:Y r≤0 ∨ P r≤0:=by by_cases e:0<Y r;exact Or.inr (n e);exact Or.inl (le_of_not_gt e)
  have nonempty:Bad.Nonempty:=⟨r,⟨⟨ar,le_rfl⟩,nb⟩⟩
  obtain ⟨b,bad,lower⟩:=compact.exists_isLeast nonempty
  have ab:a≤b:=bad.1.1
  have good(t : ℝ)(at' : a≤t)(tb : t<b):0<Y t ∧ 0<P t:=by
    by_contra! z
    have zb:Y t≤0 ∨ P t≤0:=by by_cases e:0<Y t;exact Or.inr (z e);exact Or.inl (le_of_not_gt e)
    exact not_lt_of_ge (lower (show t∈Bad from ⟨⟨at',tb.le.trans bad.1.2⟩,zb⟩)) tb
  have cY:ContinuousOn Y (Icc a b):=fun t ht=>(M.y t (ra.trans_le ht.1)).continuousAt.continuousWithinAt
  have cP:ContinuousOn P (Icc a b):=fun t ht=>(M.p t (ra.trans_le ht.1)).continuousAt.continuousWithinAt
  have my:MonotoneOn Y (Icc a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) cY
    · intro t ht;rw [interior_Icc] at ht
      exact (M.y t (ra.trans ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht;rw [interior_Icc] at ht
      rw [(M.y t (ra.trans ht.1)).deriv]
      exact mul_nonneg (both_coeff_positive (z:=z) rp hot lp (ra.trans ht.1) warm).1.le (good t ht.1.le ht.2).2.le
  have mp:MonotoneOn P (Icc a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) cP
    · intro t ht;rw [interior_Icc] at ht
      exact (M.p t (ra.trans ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht;rw [interior_Icc] at ht
      rw [(M.p t (ra.trans ht.1)).deriv]
      exact mul_nonneg (both_coeff_positive (z:=z) rp hot lp (ra.trans ht.1) warm).2.le (good t ht.1.le ht.2).1.le
  have y0:=yp.trans_le (my ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ ab)
  have p0:=pp.trans_le (mp ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ ab)
  exact bad.2.elim (fun z=>not_le.mpr y0 z) (fun z=>not_le.mpr p0 z)

theorem positive_from_tip {R lam z : ℝ} {Y P : ℝ→ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) (warm : 6≤4*lam+9*R^2)
    (M : Mode R lam z Y P) (tip : ∀ᶠ r in 𝓝[>]R,0<Y r ∧ 0<P r) :
    ∀r>R,0<Y r ∧ 0<P r:=by
  intro r h
  obtain ⟨a,A,h₁,h₂⟩:=((tip.and (Ioo_mem_nhdsGT h))).exists
  exact no_first_zero rp hot lp warm M h₁ A.1 A.2 r h₂.le

theorem momentum_monotone {R lam z : ℝ} {Y P : ℝ→ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) (warm : 6≤4*lam+9*R^2)
    (M : Mode R lam z Y P) (positive : ∀r>R,0<Y r) :
    StrictMonoOn P (Ioi R):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi R)
  · exact fun r h=>(M.p r h).continuousAt.continuousWithinAt
  · intro r h;rw [interior_Ioi] at h
    rw [(M.p r h).deriv]
    exact mul_pos (both_coeff_positive (z:=z) rp hot lp h warm).2 (positive r h)

theorem positive_source {R lam z : ℝ} {Y P : ℝ→ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) (warm : 6≤4*lam+9*R^2)
    (M : Mode R lam z Y P) (tip : ∀ᶠ r in 𝓝[>]R,0<Y r ∧ 0<P r)
    {α : ℝ} (B : Tendsto P atTop (𝓝 α)) : 0<α:=by
  have positive:=positive_from_tip rp hot lp warm M tip
  have mono:=momentum_monotone rp hot lp warm M (fun r h=>(positive r h).1)
  let a:=R+1
  have ha:R<a:=lt_add_one _
  have C:P a≤α:=ge_of_tendsto B ((eventually_gt_atTop a).mono (fun r h=>(mono ha (ha.trans h) h).le))
  exact (positive a ha).2.trans_le C

#print axioms no_first_zero
#print axioms positive_source
end AdS4CFT3.Scalar.Thermal.BF.RealWeyl
