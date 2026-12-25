import AdS4CFT3.WilsonThermalCutoff
/-! Existence of an action-crossing and actual screening beyond the
maximal connected separation in the static two-graph ansatz.
No uniqueness of the unstable branch or first-order transition is assumed. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology

theorem screened_continuous:ContinuousOn screenedPotential (Ioo 0 1):=by
  unfold screenedPotential
  exact potential_continuous.add continuousOn_const

theorem potential_crossing :
    ∃ Z:ℝ,Z∈Ioo 0 1 ∧ screenedPotential Z=0:=by
  have E:∀ᶠ z:ℝ in 𝓝[>]0, z∈Ioo 0 (1/2) ∧ screenedPotential z<0:=by
    filter_upwards [short_potential_negative,self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num:(0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds] with z h z0 z1
    exact ⟨⟨z0,z1⟩,h⟩
  obtain ⟨a,ha,hA⟩:=E.exists
  have F:∀ᶠ z:ℝ in 𝓝[<]1,z∈Ioo (1/2) 1 ∧ 0<screenedPotential z:=by
    filter_upwards [deep_potential_positive,self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num:(1/2:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with z h z1 z0
    exact ⟨⟨z0,z1⟩,h⟩
  obtain ⟨b,hb,hB⟩:=F.exists
  have ab:a≤b:=(ha.2.trans hb.1).le
  have C:ContinuousOn screenedPotential (Icc a b):=
    screened_continuous.mono (fun z hz=>⟨ha.1.trans_le hz.1,hz.2.trans_lt hb.2⟩)
  obtain ⟨z,hz,eq⟩:=intermediate_value_Icc ab C (show (0:ℝ)∈Icc (screenedPotential a) (screenedPotential b) from ⟨hA.le,hB.le⟩)
  exact ⟨z,⟨ha.1.trans_le hz.1,hz.2.trans_lt hb.2⟩,eq⟩

theorem shallow_negative_domain :
    ∃ z:ℝ,z∈Ioo 0 1 ∧ ∀ d∈Ioo (0:ℝ) z,screenedPotential d<0:=by
  have E:∀ᶠ z:ℝ in 𝓝[>]0,z∈Ioo 0 1 ∧ screenedPotential z<0:=
    near_zero.and short_potential_negative
  have h:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp E
  obtain ⟨U,hU,sub⟩:=h
  obtain ⟨ε,ep,he⟩:=Metric.mem_nhds_iff.mp hU
  let z:ℝ:=min (ε/2) (1/2)
  have zp:0<z:=lt_min (by linarith) (by norm_num)
  have z1:z<1:= (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨z,⟨zp,z1⟩,?_⟩
  intro d hd
  have dE:d<ε:=by have h:=hd.2.trans_le (min_le_left (ε/2) (1/2));linarith
  have m:d∈U:=he (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd.1];exact dE)
  exact (sub ⟨m,hd.1⟩).2

theorem small_separation_connected_wins:
    ∃ ε:ℝ,0<ε ∧ ∀ w∈Ioo (0:ℝ) ε,∃ Z:ℝ,Z∈Ioo 0 1 ∧ width Z=w ∧ screenedPotential Z<0:=by
  obtain ⟨z,hz,h⟩:=shallow_negative_domain
  have p:=width_positive hz
  refine ⟨width z,p,?_⟩
  intro w hw
  have C:=width_continuous.mono (Icc_subset_Icc le_rfl hz.2.le)
  have mem:w∈Icc (width 0) (width z):=⟨by rw [width_endpoints.1];exact hw.1.le,hw.2.le⟩
  obtain ⟨Z,hZ,eq⟩:=intermediate_value_Icc hz.1.le C mem
  have Z0:0<Z:=by
    apply lt_of_le_of_ne hZ.1
    intro e;rw [←e,width_endpoints.1] at eq;linarith [hw.1]
  have l:Z<z:=by
    apply lt_of_le_of_ne hZ.2
    intro e;rw [e] at eq;linarith [hw.2]
  exact ⟨Z,⟨Z0,l.trans hz.2⟩,eq,h Z ⟨Z0,l⟩⟩

theorem finite_screening_range:
    ∃ wmax:ℝ,0<wmax ∧ ∀ w>wmax,¬∃ Z∈Ioo (0:ℝ) 1,width Z=w:=by
  obtain ⟨Z,hZ,p,M⟩:=maximal_connected_separation
  refine ⟨width Z,p,?_⟩
  intro w hw
  rintro ⟨z,hz,eq⟩
  have l:=M z (Ioo_subset_Icc_self hz)
  rw [eq] at l;linarith

#print axioms potential_crossing
#print axioms small_separation_connected_wins
#print axioms finite_screening_range
end AdS4CFT3.WilsonThermal
