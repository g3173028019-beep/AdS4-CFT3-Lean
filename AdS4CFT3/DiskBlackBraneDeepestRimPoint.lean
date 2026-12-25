import AdS4CFT3.DiskBlackBraneCrossingChord

/-!
# Intersection curves of two off-center RT disks in the full bulk slice

For partially overlapping boundary circles, there is a unique deepest
common RT point. At each lesser depth there are exactly two points,
given by the two explicit continuous chord branches; at the last depth
one point remains, and no common meridional points exist below it.
The internal, external and tip regimes come from the actual black-brane
Euler comparison and not from a perturbative hemisphere approximation.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def thermalCommonRim (M r R d z : ℝ) := commonRim (transverseExtent M r z) (transverseExtent M R z) d
def thermalChordX (M r R d z : ℝ) := chordAbscissa (transverseExtent M r z) (transverseExtent M R z) d
def thermalChordY (M r R d z : ℝ) := chordHeight (transverseExtent M r z) (transverseExtent M R z) d

theorem shared_radius_bounds {M r R z : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (hz : z∈Icc (0:ℝ) (capDepth M r)) :
    0≤transverseExtent M r z ∧ transverseExtent M r z<transverseExtent M R z := by
  rcases eq_or_lt_of_le hz.1 with e|p
  · subst z; rw [transverseExtent_zero hM hr,transverseExtent_zero hM (hr.trans rR)]; exact ⟨hr.le,rR⟩
  · exact ⟨transverseExtent_nonnegative hM hr ⟨p,hz.2⟩,transverse_extent_order hM hr rR ⟨p,hz.2⟩⟩

theorem thermalRim_exists {M r R d z : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (dp : 0<d)
    (hz : z∈Icc (0:ℝ) (capDepth M r)) :
    (∃x y,thermalCommonRim M r R d z x y) ↔ contactGap M r R z≤d ∧ d≤contactSum M r R z := by
  have H := shared_radius_bounds hM hr rR hz
  simpa only [thermalCommonRim,contactGap,contactSum,add_comm (transverseExtent M R z)] using commonRim_exists_iff H.1 H.2.le dp

theorem thermal_chord_branches_cont {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (d : ℝ) :
    ContinuousOn (thermalChordX M r R d) (Icc 0 (capDepth M r)) ∧
    ContinuousOn (thermalChordY M r R d) (Icc 0 (capDepth M r)) := by
  have a := transverseExtent_closed_cont hM hr
  have b : ContinuousOn (transverseExtent M R) (Icc (0:ℝ) (capDepth M r)) := (transverseExtent_closed_cont hM (hr.trans rR)).mono (Icc_subset_Icc_right (capDepth_strict hM hr rR).le)
  refine ⟨(((a.pow 2).sub (b.pow 2)).add continuousOn_const).div_const _,?_⟩
  exact (((((a.add b).pow 2).sub continuousOn_const).mul (continuousOn_const.sub ((b.sub a).pow 2))).sqrt).div_const _

structure LastRimPoint (M r R d t : ℝ) : Prop where
  depth : t∈Ioc 0 (capDepth M r)
  before : ∀z∈Icc 0 (capDepth M r),z<t → strictCrossRange M r R d z
  tangent : contactGap M r R t=d ∨ contactSum M r R t=d
  after : ∀z∈Icc 0 (capDepth M r),t<z → d<contactGap M r R z ∨ contactSum M r R z<d

theorem actual_last_rim {M r R d : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (lo : R-r<d) (hi : d<R+r) :
    ∃t,LastRimPoint M r R d t := by
  rcases lt_trichotomy d (tipRadiusThreshold M r R) with l|e|g
  · obtain ⟨t,I,E,S,_⟩ := internal_last_contact hM hr rR lo l
    exact ⟨t,⟨Ioo_subset_Ioc_self I,fun z h p=>(S z h).1.mpr p,Or.inl E,fun z h p=>Or.inl ((S z h).2.mpr p)⟩⟩
  · refine ⟨capDepth M r,⟨⟨capDepth_positive hr,le_rfl⟩,?_,Or.inl ((contact_boundary_and_tip hM hr rR).2.2.1.trans e.symm),?_⟩⟩
    · intro z hz p; rw [e]; exact tip_last_contact hM hr rR ⟨hz.1,p⟩
    · intro z hz p; exact False.elim (hz.2.not_gt p)
  · obtain ⟨t,I,E,S,_⟩ := external_last_contact hM hr rR g hi
    exact ⟨t,⟨Ioo_subset_Ioc_self I,fun z h p=>(S z h).1.mpr p,Or.inr E,fun z h p=>Or.inr ((S z h).2.mpr p)⟩⟩

theorem LastRimPoint.last_unique {M r R d t : ℝ} (P : LastRimPoint M r R d t) (dp : 0<d) :
    thermalCommonRim M r R d t (thermalChordX M r R d t) 0 ∧
      ∀x y,thermalCommonRim M r R d t x y→x=thermalChordX M r R d t ∧ y=0 := by
  apply commonRim_tangency dp
  rcases P.tangent with g|s
  · exact Or.inl g.symm
  · exact Or.inr (s.symm.trans (add_comm _ _))

theorem LastRimPoint.crossing_pair {M r R d t z : ℝ} (P : LastRimPoint M r R d t) (hM : 0≤M) (hr : 0<r)
    (rR : r<R) (dp : 0<d) (hz : z∈Icc (0:ℝ) (capDepth M r)) (before : z<t) :
    0<thermalChordY M r R d z ∧ thermalCommonRim M r R d z (thermalChordX M r R d z) (thermalChordY M r R d z) ∧
    thermalCommonRim M r R d z (thermalChordX M r R d z) (-(thermalChordY M r R d z)) ∧
    ∀x y,thermalCommonRim M r R d z x y→x=thermalChordX M r R d z ∧ (y=thermalChordY M r R d z ∨ y= -(thermalChordY M r R d z)) := by
  have I := P.before z hz before
  exact commonRim_two_points (shared_radius_bounds hM hr rR hz).2.le dp I.1 (I.2.trans_eq (add_comm _ _))

theorem LastRimPoint.no_cross_below {M r R d t z : ℝ} (P : LastRimPoint M r R d t) (hM : 0≤M) (hr : 0<r)
    (rR : r<R) (dp : 0<d) (hz : z∈Icc (0:ℝ) (capDepth M r)) (deep : t<z) : ¬∃x y,thermalCommonRim M r R d z x y := by
  intro h; obtain ⟨g,s⟩ := (thermalRim_exists hM hr rR dp hz).mp h
  rcases P.after z hz deep with a|b
  · exact g.not_gt a
  · exact s.not_gt b

theorem deepest_point_unique {M r R d : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (lo : R-r<d) (hi : d<R+r) :
    ∃!t,LastRimPoint M r R d t := by
  obtain ⟨t,K⟩ := actual_last_rim hM hr rR lo hi
  have dp := (sub_pos.mpr rR).trans lo
  refine ⟨t,K,?_⟩
  intro s S
  rcases lt_trichotomy s t with l|e|g
  · exact False.elim (S.no_cross_below hM hr rR dp (Ioc_subset_Icc_self K.depth) l ⟨_,_,(K.last_unique dp).1⟩)
  · exact e
  · exact False.elim (K.no_cross_below hM hr rR dp (Ioc_subset_Icc_self S.depth) g ⟨_,_,(S.last_unique dp).1⟩)

#print axioms deepest_point_unique
end AdS4CFT3.DiskThermal.BlackBrane
