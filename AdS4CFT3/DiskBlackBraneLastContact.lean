import AdS4CFT3.DiskBlackBraneSectionSeparation

/-!
# Last-contact depth of two partially overlapping RT disks

If the boundary rims cross, let D be the radius of the larger disk
at the tip of the smaller one. A separation d<D gives an internal
last tangency; d>D gives an external last tangency; d=D means the
two rims keep crossing until they touch at the smaller tip. Each
critical depth exists uniquely, with both inequalities strict before
it and the appropriate inequality reversed afterwards.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def strictCrossRange (M r R d z : ℝ) : Prop :=
  contactGap M r R z<d ∧ d<contactSum M r R z

private theorem mono_level {h d : ℝ} {f : ℝ→ℝ} (hp : 0<h) (mono : StrictMonoOn f (Icc 0 h))
    (cont : ContinuousOn f (Icc 0 h)) (lo : f 0<d) (hi : d<f h) :
    ∃z∈Ioo (0:ℝ) h, f z=d ∧ ∀w∈Icc (0:ℝ) h, (f w<d ↔ w<z) ∧ (d<f w ↔ z<w) := by
  obtain ⟨z,I,E⟩ := intermediate_value_Icc hp.le cont (show d∈Icc (f 0) (f h) from ⟨lo.le,hi.le⟩)
  have p := (mono.lt_iff_lt ⟨le_rfl,hp.le⟩ I).mp (lo.trans_eq E.symm)
  have l := (mono.lt_iff_lt I ⟨hp.le,le_rfl⟩).mp (E.trans_lt hi)
  exact ⟨z,⟨p,l⟩,E,fun w hw=>by rw [←E]; exact ⟨mono.lt_iff_lt hw I,mono.lt_iff_lt I hw⟩⟩

private theorem anti_level {h d : ℝ} {f : ℝ→ℝ} (hp : 0<h) (mono : StrictAntiOn f (Icc 0 h))
    (cont : ContinuousOn f (Icc 0 h)) (lo : f h<d) (hi : d<f 0) :
    ∃z∈Ioo (0:ℝ) h, f z=d ∧ ∀w∈Icc (0:ℝ) h, (d<f w ↔ w<z) ∧ (f w<d ↔ z<w) := by
  obtain ⟨z,I,E⟩ := intermediate_value_Icc' hp.le cont (show d∈Icc (f h) (f 0) from ⟨lo.le,hi.le⟩)
  have p := (mono.lt_iff_gt I ⟨le_rfl,hp.le⟩).mp (E.trans_lt hi)
  have l := (mono.lt_iff_gt ⟨hp.le,le_rfl⟩ I).mp (lo.trans_eq E.symm)
  exact ⟨z,⟨p,l⟩,E,fun w hw=>by rw [←E]; exact ⟨mono.lt_iff_gt I hw,mono.lt_iff_gt hw I⟩⟩

theorem sum_above_tip {M r R z : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (hz : z∈Icc (0:ℝ) (capDepth M r)) :
    tipRadiusThreshold M r R≤contactSum M r R z := by
  rw [←(contact_boundary_and_tip hM hr rR).2.2.2]
  exact (contactSum_decreasing hM hr rR).antitoneOn hz ⟨(capDepth_positive hr).le,le_rfl⟩ hz.2

theorem gap_below_tip {M r R z : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (hz : z∈Icc (0:ℝ) (capDepth M r)) :
    contactGap M r R z≤tipRadiusThreshold M r R := by
  rw [←(contact_boundary_and_tip hM hr rR).2.2.1]
  exact (thermal_gap_grows hM hr rR).monotoneOn hz ⟨(capDepth_positive hr).le,le_rfl⟩ hz.2

theorem internal_last_contact {M r R d : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R)
    (outside : R-r<d) (low : d<tipRadiusThreshold M r R) :
    ∃ t∈Ioo (0:ℝ) (capDepth M r), contactGap M r R t=d ∧
      (∀z∈Icc (0:ℝ) (capDepth M r), (strictCrossRange M r R d z ↔ z<t) ∧ (d<contactGap M r R z ↔ t<z)) ∧
      ∀u∈Icc (0:ℝ) (capDepth M r),contactGap M r R u=d → u=t := by
  obtain ⟨B,_,T,_⟩ := contact_boundary_and_tip hM hr rR
  obtain ⟨t,ht,E,K⟩ := mono_level (capDepth_positive hr) (thermal_gap_grows hM hr rR) (contactGap_cont hM hr rR)
    (B.trans_lt outside) (low.trans_eq T.symm)
  refine ⟨t,ht,E,?_,fun u hu g=>(thermal_gap_grows hM hr rR).injOn hu (Ioo_subset_Icc_self ht) (g.trans E.symm)⟩
  intro z hz
  have positive := low.trans_le (sum_above_tip hM hr rR hz)
  exact ⟨⟨fun H=>(K z hz).1.mp H.1,fun h=>⟨(K z hz).1.mpr h,positive⟩⟩,(K z hz).2⟩

theorem external_last_contact {M r R d : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R)
    (high : tipRadiusThreshold M r R<d) (inside : d<R+r) :
    ∃ t∈Ioo (0:ℝ) (capDepth M r), contactSum M r R t=d ∧
      (∀z∈Icc (0:ℝ) (capDepth M r), (strictCrossRange M r R d z ↔ z<t) ∧ (contactSum M r R z<d ↔ t<z)) ∧
      ∀u∈Icc (0:ℝ) (capDepth M r),contactSum M r R u=d → u=t := by
  obtain ⟨_,B,_,T⟩ := contact_boundary_and_tip hM hr rR
  obtain ⟨t,ht,E,K⟩ := anti_level (capDepth_positive hr) (contactSum_decreasing hM hr rR) (contactSum_cont hM hr rR)
    (T.trans_lt high) (inside.trans_eq B.symm)
  refine ⟨t,ht,E,?_,fun u hu g=>(contactSum_decreasing hM hr rR).injOn hu (Ioo_subset_Icc_self ht) (g.trans E.symm)⟩
  intro z hz
  have positive := (gap_below_tip hM hr rR hz).trans_lt high
  exact ⟨⟨fun H=>(K z hz).1.mp H.2,fun h=>⟨positive,(K z hz).1.mpr h⟩⟩,(K z hz).2⟩

theorem tip_last_contact {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) {z : ℝ}
    (hz : z∈Ico (0:ℝ) (capDepth M r)) : strictCrossRange M r R (tipRadiusThreshold M r R) z := by
  have edge : capDepth M r∈Icc (0:ℝ) (capDepth M r) := ⟨(capDepth_positive hr).le,le_rfl⟩
  obtain ⟨_,_,G,S⟩ := contact_boundary_and_tip hM hr rR
  exact ⟨((thermal_gap_grows hM hr rR) (Ico_subset_Icc_self hz) edge hz.2).trans_eq G,
    S.symm.trans_lt (contactSum_decreasing hM hr rR (Ico_subset_Icc_self hz) edge hz.2)⟩

#print axioms internal_last_contact
#print axioms external_last_contact
end AdS4CFT3.DiskThermal.BlackBrane
