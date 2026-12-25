import AdS4CFT3.DiskBlackBraneSectionSeparation

/-!
# Radial projection of a genuine disk, including its inverse derivative

Projection of the rotational extremal to its boundary disk has no interior
vertical fold. This chart is different from the polar star graph: an
independent competitor graph over the boundary plane need not be star shaped.
The chart gives the genuine proper height as a function of planar radius.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def properAltitude (M R ρ : ℝ) : ℝ := by
  classical
  exact if h:∃z∈Icc (0:ℝ) (capDepth M R),transverseExtent M R z=ρ then h.choose else 0

theorem properAltitude_spec {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Icc (0:ℝ) R) :
    properAltitude M R ρ∈Icc (0:ℝ) (capDepth M R) ∧ transverseExtent M R (properAltitude M R ρ)=ρ := by
  have I := intermediate_value_Icc' (capDepth_positive (M:=M) hr).le (transverseExtent_closed_cont hM hr)
  have J := I (show ρ∈Icc (transverseExtent M R (capDepth M R)) (transverseExtent M R 0) by
    rwa [transverseExtent_tip hM hr,transverseExtent_zero hM hr])
  obtain ⟨z,hz,E⟩ := J
  have P : ∃z∈Icc (0:ℝ) (capDepth M R),transverseExtent M R z=ρ := ⟨z,hz,E⟩
  rw [properAltitude,dite_eq_left P]; exact P.choose_spec

theorem properAltitude_inverse {M R z : ℝ} (hM : 0≤M) (hr : 0<R) (hz : z∈Icc (0:ℝ) (capDepth M R)) :
    properAltitude M R (transverseExtent M R z)=z := by
  have H := transverseExtent_decreasing hM hr
  have m : transverseExtent M R z∈Icc (0:ℝ) R := by
    exact ⟨(transverseExtent_tip hM hr).symm.trans_le (H.antitoneOn hz ⟨(capDepth_positive hr).le,le_rfl⟩ hz.2),
      (H.antitoneOn ⟨le_rfl,(capDepth_positive hr).le⟩ hz hz.1).trans_eq (transverseExtent_zero hM hr)⟩
  obtain ⟨A,B⟩ := properAltitude_spec hM hr m; exact H.injOn A hz B

theorem properAltitude_endpoints {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    properAltitude M R 0=capDepth M R ∧ properAltitude M R R=0 := by
  have hp := capDepth_positive (M:=M) hr
  constructor
  · simpa only [transverseExtent_tip hM hr] using properAltitude_inverse hM hr (show capDepth M R∈Icc (0:ℝ) (capDepth M R) from ⟨hp.le,le_rfl⟩)
  · simpa only [transverseExtent_zero hM hr] using properAltitude_inverse hM hr (show (0:ℝ)∈Icc 0 (capDepth M R) from ⟨le_rfl,hp.le⟩)

theorem properAltitude_decreasing {M R : ℝ} (hM : 0≤M) (hr : 0<R) : StrictAntiOn (properAltitude M R) (Icc 0 R) := by
  intro a ha b hb lt
  obtain ⟨A,U⟩ := properAltitude_spec hM hr ha
  obtain ⟨B,V⟩ := properAltitude_spec hM hr hb
  exact ((transverseExtent_decreasing hM hr).lt_iff_gt A B).mp (U.trans_lt (lt.trans_eq V.symm))

theorem properAltitude_inside {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    properAltitude M R ρ∈Ioo (0:ℝ) (capDepth M R) := by
  obtain ⟨lo,hi⟩ := properAltitude_endpoints hM hr
  have H := properAltitude_decreasing hM hr
  exact ⟨hi.symm.trans_lt (H (Ioo_subset_Icc_self hρ) ⟨hr.le,le_rfl⟩ hρ.2),
    (H ⟨le_rfl,hr.le⟩ (Ioo_subset_Icc_self hρ) hρ.1).trans_eq lo⟩

theorem properAltitude_contAt {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    ContinuousAt (properAltitude M R) ρ := by
  have H := properAltitude_inside hM hr hρ
  let G := transverseExtent M R
  have W := properAltitude_spec hM hr (Ioo_subset_Icc_self hρ)
  have ord := transverseExtent_decreasing hM hr
  apply tendsto_order.mpr; constructor
  · intro a ha
    obtain ⟨b,L,U⟩ := exists_between (max_lt H.1 ha)
    have I : b∈Ioo (0:ℝ) (capDepth M R) := ⟨(le_max_left _ _).trans_lt L,U.trans H.2⟩
    have q := (ord (Ioo_subset_Icc_self I) W.1 U)
    rw [W.2] at q
    filter_upwards [Ioo_mem_nhds hρ.1 hρ.2,gt_mem_nhds q] with y hy B
    obtain ⟨J,E⟩ := properAltitude_spec hM hr (Ioo_subset_Icc_self hy)
    exact ((le_max_right _ _).trans_lt L).trans ((ord.lt_iff_gt J (Ioo_subset_Icc_self I)).mp (E.trans_lt B))
  · intro a ha
    obtain ⟨b,L,U⟩ := exists_between (lt_min H.2 ha)
    have I : b∈Ioo (0:ℝ) (capDepth M R) := ⟨H.1.trans L,U.trans_le (min_le_left _ _)⟩
    have q := (ord W.1 (Ioo_subset_Icc_self I) L)
    rw [W.2] at q
    filter_upwards [Ioo_mem_nhds hρ.1 hρ.2,lt_mem_nhds q] with y hy B
    obtain ⟨J,E⟩ := properAltitude_spec hM hr (Ioo_subset_Icc_self hy)
    exact ((ord.lt_iff_gt (Ioo_subset_Icc_self I) J).mp (B.trans_eq E.symm)).trans (U.trans_le (min_le_right _ _))

theorem properAltitude_d {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    HasDerivAt (properAltitude M R) (transverseSlope M R (properAltitude M R ρ))⁻¹ ρ := by
  have H := properAltitude_inside hM hr hρ
  apply HasDerivAt.of_local_left_inverse (properAltitude_contAt hM hr hρ) (fixedDepth_dimension_derivative hM hr H) (transverseSlope_neg hM hr H).ne
  filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with x hx; exact (properAltitude_spec hM hr (Ioo_subset_Icc_self hx)).2

#print axioms properAltitude_d
end AdS4CFT3.DiskThermal.BlackBrane
