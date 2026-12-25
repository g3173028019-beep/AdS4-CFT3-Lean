import AdS4CFT3.DiskBlackBraneVerticalSupport

/-!
# Continuity of all terms of the planar graph area comparison

All data in the compact-annular comparison are actual functions on the
whole interior of the boundary disk. The test profile is only required
to be C¹ there (and the angular derivative continuous along each ray);
the Schwarzschild horizon is excluded, not cut off at a fixed distance.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem altitude_exterior {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    properAltitude M R ρ∈exteriorHeight M :=
  ⟨(properAltitude_inside hM hr hρ).1,depth_branch_exterior hM hr (Ioo_subset_Ioc_self (properAltitude_inside hM hr hρ))⟩

theorem transportedSlope_contAt {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    ContinuousAt (fun x=>transverseSlope M R (properAltitude M R x)) ρ :=
  (transverseSlope_contAt hM hr (properAltitude_inside hM hr hρ)).comp (x:=ρ) (properAltitude_contAt hM hr hρ)

theorem altitudeSlope_contAt {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    ContinuousAt (altitudeSlope M R) ρ :=
  (transportedSlope_contAt hM hr hρ).inv₀ (transverseSlope_neg hM hr (properAltitude_inside hM hr hρ)).ne

theorem leafNormal_contAt {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    ContinuousAt (leafNormalR M R) ρ ∧ ContinuousAt (leafNormalZ M R) ρ := by
  let u := properAltitude M R
  let s (x : ℝ) := transverseSlope M R (u x)
  have H := properAltitude_contAt hM hr hρ
  have S := transportedSlope_contAt hM hr hρ
  have E := altitude_exterior hM hr hρ
  have B := (opticalStretch_d E.2).continuousAt.comp (x:=ρ) H
  have Q : ContinuousAt (fun x=>depthRoot M (u x) (s x)) ρ :=
    (((radialMetric_d E.2).continuousAt.comp (x:=ρ) H).add (S.pow 2)).sqrt
  exact ⟨B.div Q (depthRoot_pos E.2 _).ne',S.neg.div Q (depthRoot_pos E.2 _).ne'⟩

theorem verticalArea_contWithin {M ρ : ℝ} {v p q : ℝ→ℝ} {I : Set ℝ} (hρ : 0<ρ) (Z : v ρ∈exteriorHeight M)
    (V : ContinuousWithinAt v I ρ) (P : ContinuousWithinAt p I ρ) (Q : ContinuousWithinAt q I ρ) :
    ContinuousWithinAt (fun x=>verticalAreaDensity M x (v x) (p x) (q x)) I ρ := by
  have A := (radialMetric_d Z.2).continuousAt.comp_continuousWithinAt V
  unfold verticalAreaDensity orientedPatchArea
  exact continuousWithinAt_id.mul (((continuousWithinAt_const.add
    (A.mul ((P.neg.pow 2).add ((Q.neg.div continuousWithinAt_id hρ.ne').pow 2)))).sqrt).div
    (V.pow 2) (pow_ne_zero 2 Z.1.ne'))

theorem leafVerticalArea_contAt {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    ContinuousAt (leafVerticalArea M R) ρ := by
  rw [←continuousWithinAt_univ]
  exact verticalArea_contWithin hρ.1 (altitude_exterior hM hr hρ) (properAltitude_contAt hM hr hρ).continuousWithinAt
    (altitudeSlope_contAt hM hr hρ).continuousWithinAt continuousWithinAt_const

def weightedHeightGap (M R l : ℝ) (v : ℝ→ℝ) (ρ : ℝ) :=
  ρ*leafNormalZ M R ρ*heightRemainder M l (properAltitude M R ρ) (v ρ)

theorem weightedHeightGap_contWithin {M R l ρ : ℝ} {v : ℝ→ℝ} {I : Set ℝ} (hM : 0≤M) (hr : 0<R)
    (hρ : ρ∈Ioo (0:ℝ) R) (L : l∈exteriorHeight M) (Z : v ρ∈exteriorHeight M) (V : ContinuousWithinAt v I ρ) :
    ContinuousWithinAt (weightedHeightGap M R l v) I ρ := by
  have H := properAltitude_contAt hM hr hρ
  have E := altitude_exterior hM hr hρ
  have A := (warpSlope_d E.1 E.2).continuousAt.comp (x:=ρ) H
  have U := (opticalHeight_d hM L E).continuousAt.comp (x:=ρ) H
  have B := (opticalHeight_d hM L Z).continuousAt.comp_continuousWithinAt V
  exact (continuousWithinAt_id.mul (leafNormal_contAt hM hr hρ).2.continuousWithinAt).mul
    (((continuousWithinAt_const.div (V.pow 2) (pow_ne_zero 2 Z.1.ne')).sub
    (continuousWithinAt_const.div (H.continuousWithinAt.pow 2) (pow_ne_zero 2 E.1.ne'))).sub
    (A.continuousWithinAt.mul (B.sub U.continuousWithinAt)))

theorem heightWorkRate_contWithin {M R l ρ : ℝ} {v p : ℝ→ℝ} {I : Set ℝ} (hM : 0≤M) (hr : 0<R)
    (hρ : ρ∈Ioo (0:ℝ) R) (L : l∈exteriorHeight M) (Z : v ρ∈exteriorHeight M)
    (V : ContinuousWithinAt v I ρ) (P : ContinuousWithinAt p I ρ) :
    ContinuousWithinAt (fun x=>heightWorkRate M R l x (v x) (p x)) I ρ := by
  have H := properAltitude_contAt hM hr hρ
  have E := altitude_exterior hM hr hρ
  have A := (warpSlope_d E.1 E.2).continuousAt.comp (x:=ρ) H
  have U := (opticalHeight_d hM L E).continuousAt.comp (x:=ρ) H
  have B := (opticalHeight_d hM L Z).continuousAt.comp_continuousWithinAt V
  have O := (opticalDensity_cont.continuousAt ((exteriorHeight_open M).mem_nhds Z)).comp_continuousWithinAt V
  have O' := (opticalDensity_cont.continuousAt ((exteriorHeight_open M).mem_nhds E)).comp (x:=ρ) H
  obtain ⟨nr,nz⟩ := leafNormal_contAt hM hr hρ
  exact (((continuousWithinAt_id.neg.mul A.continuousWithinAt).mul nz.continuousWithinAt).mul (B.sub U.continuousWithinAt)).add
    ((continuousWithinAt_id.mul nr.continuousWithinAt).mul ((O.mul P).sub
      (O'.continuousWithinAt.mul (altitudeSlope_contAt hM hr hρ).continuousWithinAt)))

#print axioms heightWorkRate_contWithin
end AdS4CFT3.DiskThermal.BlackBrane
