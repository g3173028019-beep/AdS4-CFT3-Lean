import AdS4CFT3.DiskBlackBraneCalibratedCurrent

/-!
# The actual thermal wedge minimizes relative boundary-current mass, uniquely in volume

The disk's occupation is a true Borel object. Its relative current mass
is exactly its geometric RT area. All competing Borel occupations of
finite relative current mass obey a quantitative excess with respect
to this *same* functional. Thus there is an attained minimizer, not
just a universal lower bound by the area of a comparison graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem altitude_outside_zero {M R x : ℝ} (hM : 0≤M) (hr : 0<R) (out : x∉Icc (0:ℝ) R) :
    properAltitude M R x=0 := by
  classical
  have H : ¬∃z∈Icc (0:ℝ) (capDepth M R),transverseExtent M R z=x := by
    rintro ⟨z,hz,rfl⟩
    have A := (transverseExtent_decreasing hM hr).antitoneOn
    exact out ⟨(transverseExtent_tip hM hr).symm.trans_le (A hz ⟨(capDepth_positive hr).le,le_rfl⟩ hz.2),
      (A ⟨le_rfl,(capDepth_positive hr).le⟩ hz hz.1).trans_eq (transverseExtent_zero hM hr)⟩
  simp only [properAltitude,dite_eq_right H]

theorem properAltitude_measurable {M R : ℝ} (hM : 0≤M) (hr : 0<R) : Measurable (properAltitude M R) := by
  let f (x : ℝ) := properAltitude M R (boxClip 0 R x)
  have A : Antitone f := fun x y xy=>(properAltitude_decreasing hM hr).antitoneOn (boxClip_mem hr.le x)
    (boxClip_mem hr.le y) (max_le_max_left _ (min_le_min_right _ xy))
  have H : properAltitude M R=(Icc (0:ℝ) R).indicator f := by
    funext x; by_cases hx : x∈Icc (0:ℝ) R
    · rw [indicator_of_mem hx]; simp only [f,boxClip_fixed hx]
    · rw [indicator_of_notMem hx,altitude_outside_zero hM hr hx]
  rw [H]; exact A.measurable.indicator measurableSet_Icc

theorem reference_borel {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    BorelOccupation B (referenceOccupancy M R) := by
  constructor
  · apply Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd)
      ((properAltitude_measurable hM hr).comp (measurable_fst.comp measurable_snd))) measurable_const measurable_const
  · intro φ hφ x hx z hz; unfold referenceOccupancy leafFill; split_ifs <;> norm_num

theorem reference_bulk_defect_zero {M R : ℝ} (B : ExteriorBox M R) : totalVolumeDefect B (referenceOccupancy M R)=0 := by
  simp [totalVolumeDefect,defectColumn,referenceOccupancy]

theorem reference_current_exact {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    relativeCurrentMass B (referenceOccupancy M R)=2*π*leafAnnulusRayArea M R B.a B.b := by
  let θ := referenceOccupancy M R
  let A := 2*π*leafAnnulusRayArea M R B.a B.b
  have O := reference_borel B hM hr
  have U : A∈upperBounds (currentScores B θ) := by
    rintro y ⟨T,P,I,rfl⟩; exact reference_probe_upper B hM hr P I
  have E : (trueProbe M R).currentScore B θ=A := by
    rw [trueProbe_current_exact B hM hr O,reference_bulk_defect_zero,add_zero]
  have mem : A∈currentScores B θ := ⟨trueProbe M R,trueProbe_admissible B hM hr,trueProbe_current_integrable B hM hr O,E⟩
  exact le_antisymm (csSup_le ⟨A,mem⟩ U) (le_csSup ⟨A,U⟩ mem)

theorem local_current_minimizer {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : BorelOccupation B θ) (finiteArea : BddAbove (currentScores B θ)) :
    relativeCurrentMass B (referenceOccupancy M R)≤relativeCurrentMass B θ := by
  rw [reference_current_exact B hM hr]
  have H := trueProbe_current_bound B hM hr S finiteArea
  linarith only [H,volume_defect_nonneg B θ]

theorem relative_current_quadratic {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    ∃c>0,∀θ : ℝ→ℝ→ℝ→ℝ,BorelOccupation B θ → BddAbove (currentScores B θ) →
      c*(bulkMismatchMass B θ)^2≤relativeCurrentMass B θ-relativeCurrentMass B (referenceOccupancy M R) := by
  obtain ⟨ν,pos,floor⟩ := compact_normal_floor B hM hr
  let c := boxStiffness B ν/(4*annularCoordinateArea B)
  have cp : 0<c := div_pos (boxStiffness_pos B pos) (mul_pos (by norm_num) (annularCoordinateArea_pos B))
  refine ⟨c,cp,?_⟩
  intro θ S fin; rw [reference_current_exact B hM hr]
  have Q := quadratic_bulk_defect B hM hr pos floor (S.finiteCalibration hM hr) (S.finiteMismatch hM hr)
  have H := trueProbe_current_bound B hM hr S fin
  have E : c*(bulkMismatchMass B θ)^2=boxStiffness B ν*(bulkMismatchMass B θ)^2/(4*annularCoordinateArea B) := by dsimp [c]; ring
  linarith only [E,Q,H]

theorem current_minimizer_volume_unique {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : BorelOccupation B θ) (fin : BddAbove (currentScores B θ))
    (eq : relativeCurrentMass B θ=relativeCurrentMass B (referenceOccupancy M R)) : bulkMismatchMass B θ=0 := by
  obtain ⟨c,cp,F⟩ := relative_current_quadratic B hM hr
  have H := F θ S fin; rw [eq,sub_self] at H
  by_contra n; exact H.not_gt (mul_pos cp (sq_pos_of_ne_zero n))

#print axioms reference_current_exact
#print axioms relative_current_quadratic
end AdS4CFT3.DiskThermal.BlackBrane
