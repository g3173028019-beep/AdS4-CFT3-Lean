import AdS4CFT3.DiskBlackBraneDepthCap

/-!
# Displaced-disk comparison from cylindrical Euler data

If two ordered positive cylindrical radii solve the proper-depth
Euler equation and the smaller tip gives terminal slope separation,
then the transverse-radius gap strictly increases with depth.
This is the global comparison step for displaced thermal disks.
The premises on the fixed-depth Euler equation are explicit; the
polar area identity alone is not taken as proof of those equations.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

private theorem downward_zero_barrier {a b : ℝ} {F : ℝ→ℝ} (ab : a≤b) (C : ContinuousOn F (Icc a b))
    (endPos : 0<F b) (drop : ∀x∈Ico a b, F x=0 → ∃d<0, HasDerivAt F d x) : 0<F a := by
  by_contra n
  let V := Icc a b ∩ F ⁻¹' Iic 0
  have K : IsCompact V := isCompact_Icc.of_isClosed_subset (C.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨x,H⟩ := K.exists_isGreatest (show V.Nonempty from ⟨a,⟨⟨le_rfl,ab⟩,le_of_not_gt n⟩⟩)
  have I : x∈Icc a b := H.1.1
  have lo : F x≤0 := H.1.2
  have xb : x<b := lt_of_le_of_ne I.2 (by rintro rfl; exact endPos.not_ge lo)
  have near (y : ℝ) (hy : y∈Ioo x b) : 0<F y := by
    by_contra o; exact hy.1.not_ge (H.2 (show y∈V from ⟨⟨I.1.trans hy.1.le,hy.2.le⟩,le_of_not_gt o⟩))
  have N : Icc a b∈𝓝[>] x := mem_of_superset (Ioo_mem_nhdsGT xb) (fun y h=>⟨I.1.trans h.1.le,h.2.le⟩)
  have T : Tendsto F (𝓝[>] x) (𝓝 (F x)) := (C x I).mono_of_mem_nhdsWithin N
  have pos : 0≤F x := ge_of_tendsto T (by filter_upwards [Ioo_mem_nhdsGT xb] with y hy; exact (near y hy).le)
  have eq := le_antisymm lo pos
  obtain ⟨d,dn,D⟩ := drop x ⟨I.1,xb⟩ eq
  have S := (hasDerivWithinAt_iff_tendsto_slope' (s:=Ioi x) (by simp)).mp D.hasDerivWithinAt
  have G : ∀ᶠ y in 𝓝[>] x, 0≤slope F x y := by
    filter_upwards [Ioo_mem_nhdsGT xb] with y hy
    rw [_root_.slope_def_field,eq,sub_zero]
    exact div_nonneg (near y hy).le (sub_nonneg.mpr hy.1.le)
  exact dn.not_ge (ge_of_tendsto S G)

structure CylinderPair (M h : ℝ) (r s R S : ℝ→ℝ) : Prop where
  capPos : 0<h
  smallCont : ContinuousOn r (Icc 0 h)
  largeCont : ContinuousOn R (Icc 0 h)
  radialOrder : ∀z∈Ioo 0 h, 0<r z ∧ r z<R z
  exterior : ∀z∈Ioo 0 h, M*z^3<1
  smallD : ∀z∈Ioo 0 h, HasDerivAt r (s z) z
  largeD : ∀z∈Ioo 0 h, HasDerivAt R (S z) z
  smallEuler : ∀z∈Ioo 0 h, HasDerivAt s (depthAccel M z (r z) (s z)) z
  largeEuler : ∀z∈Ioo 0 h, HasDerivAt S (depthAccel M z (R z) (S z)) z
  terminal : ∀a∈Ioo 0 h, ∃b∈Ioo a h, s b<S b

theorem CylinderPair.slopeOrder {M h : ℝ} {r s R S : ℝ→ℝ} (P : CylinderPair M h r s R S)
    {a : ℝ} (ha : a∈Ioo (0:ℝ) h) : s a<S a := by
  obtain ⟨b,hb,L⟩ := P.terminal a ha
  let F (x : ℝ) := S x-s x
  have D (x : ℝ) (hx : x∈Ioo (0:ℝ) h) := (P.largeEuler x hx).fun_sub (P.smallEuler x hx)
  have sub : Icc a b⊆Ioo (0:ℝ) h := fun x hx=>⟨ha.1.trans_le hx.1,hx.2.trans_lt hb.2⟩
  apply sub_pos.mp (downward_zero_barrier (F:=F) hb.1.le (fun x hx=>(D x (sub hx)).continuousAt.continuousWithinAt) (sub_pos.mpr L) ?_)
  intro x hx e
  have inside := sub (Ico_subset_Icc_self hx)
  have same : S x=s x := sub_eq_zero.mp e
  refine ⟨_,?_,D x inside⟩
  rw [same]
  exact sub_neg.mpr (at_equal_slope_curvature (P.exterior x inside) (P.radialOrder x inside).1 (P.radialOrder x inside).2)

theorem CylinderPair.gapStrictMono {M h : ℝ} {r s R S : ℝ→ℝ} (P : CylinderPair M h r s R S) :
    StrictMonoOn (fun z=>R z-r z) (Icc 0 h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (P.largeCont.sub P.smallCont)
  intro z hz; rw [interior_Icc] at hz
  change 0<deriv (fun y=>R y-r y) z
  rw [((P.largeD z hz).fun_sub (P.smallD z hz)).deriv]
  exact sub_pos.mpr (P.slopeOrder hz)

theorem CylinderPair.displaced_sections {X : Type*} [PseudoMetricSpace X] {M h : ℝ} {r s R S : ℝ→ℝ}
    (P : CylinderPair M h r s R S) {c C : X} (nested : dist c C≤R 0-r 0) {z : ℝ} (hz : z∈Ioc (0:ℝ) h) :
    Metric.closedBall c (r z)⊆Metric.ball C (R z) := by
  have D := P.gapStrictMono (show (0:ℝ)∈Icc 0 h from ⟨le_rfl,P.capPos.le⟩) (Ioc_subset_Icc_self hz) hz.1
  intro x hx; apply Metric.mem_ball.mpr
  have Q := dist_triangle x c C
  have B := Metric.mem_closedBall.mp hx
  linarith only [Q,B,nested,D]

#print axioms CylinderPair.displaced_sections
end AdS4CFT3.DiskThermal.BlackBrane
