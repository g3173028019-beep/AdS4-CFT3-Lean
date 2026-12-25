import AdS4CFT3.DiskBlackBraneBorelBox

/-!
# Every bounded Borel occupation satisfies the stability hypotheses

Only Lebesgue measurability on a finite physical cylinder matters for
arbitrary competing regions. Here a global Borel representative is used;
outside-box values can be chosen freely. Clipping physical coordinates
gives bounded measurable extensions of the leaf and its divergence, so
both the calibrated volume and the symmetric-difference mass have all
the required integrability properties. No smooth competitor input remains.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def boxClip (a b x : ℝ) := max a (min x b)
theorem boxClip_mem {a b : ℝ} (ab : a≤b) (x : ℝ) : boxClip a b x∈Icc a b :=
  ⟨le_max_left _ _,max_le ab (min_le_right _ _)⟩
theorem boxClip_fixed {a b x : ℝ} (hx : x∈Icc a b) : boxClip a b x=x := by
  rw [boxClip,min_eq_left hx.2,max_eq_right hx.1]
theorem boxClip_cont (a b : ℝ) : Continuous (boxClip a b) := by unfold boxClip; fun_prop

def clippedAltitude {M R : ℝ} (B : ExteriorBox M R) (x : ℝ) := properAltitude M R (boxClip B.a B.b x)
def clippedDivergence {M R : ℝ} (B : ExteriorBox M R) (p : ℝ×ℝ) :=
  cylinderDivergence M R (boxClip B.a B.b p.1) (boxClip B.lower B.upper p.2)

theorem clippedAltitude_cont {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    Continuous (clippedAltitude B) := by
  apply continuous_iff_continuousAt.mpr; intro x
  exact (properAltitude_contAt hM hr (B.radial_mem (boxClip_mem B.radial.le x))).comp (x:=x) (boxClip_cont _ _).continuousAt

theorem clippedDivergence_cont {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) : Continuous (clippedDivergence B) := by
  apply continuous_iff_continuousAt.mpr; intro p
  let x := boxClip B.a B.b p.1
  let z := boxClip B.lower B.upper p.2
  have X := B.radial_mem (boxClip_mem B.radial.le p.1)
  have E := B.exterior_mem hM (boxClip_mem B.deep.le p.2)
  have cx : ContinuousAt (fun p:ℝ×ℝ=>boxClip B.a B.b p.1) p := ((boxClip_cont _ _).comp continuous_fst).continuousAt
  have cz : ContinuousAt (fun p:ℝ×ℝ=>boxClip B.lower B.upper p.2) p := ((boxClip_cont _ _).comp continuous_snd).continuousAt
  have W := (warpSlope_d E.1 E.2).continuousAt.comp (x:=p) cz
  have U := (properAltitude_contAt hM hr X).comp (x:=p) cx
  have H := altitude_exterior hM hr X
  have K := (warpSlope_d H.1 H.2).continuousAt.comp (x:=p) U
  have O := (opticalDensity_cont.continuousAt ((exteriorHeight_open M).mem_nhds E)).comp (x:=p) cz
  have N := (leafNormal_contAt hM hr X).2.comp (x:=p) cx
  exact cx.mul ((O.mul N).mul (W.sub K))

theorem bounded_source_box {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    ∃K,∀x∈Icc B.a B.b,∀z∈Icc B.lower B.upper,|clippedDivergence B (x,z)|≤K := by
  have C := (clippedDivergence_cont B hM hr).abs
  obtain ⟨K,P⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (f:=fun p:ℝ×ℝ=>|clippedDivergence B p|)
    (K:=Icc B.a B.b ×ˢ Icc B.lower B.upper) C.continuousOn
  exact ⟨K,fun x hx z hz=>P (Set.mem_image_of_mem _ (show (x,z)∈Icc B.a B.b ×ˢ Icc B.lower B.upper from ⟨hx,hz⟩))⟩

structure BorelOccupation {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) : Prop where
  measurable : Measurable (fun p:SpatialPoint=>θ p.1 p.2.1 p.2.2)
  bounds : ∀φ∈Icc 0 (2*π),∀x∈Icc B.a B.b,∀z∈Icc B.lower B.upper,θ φ x z∈Icc 0 1

theorem BorelOccupation.finiteCalibration {M R : ℝ} {B : ExteriorBox M R} {θ : ℝ→ℝ→ℝ→ℝ} (S : BorelOccupation B θ)
    (hM : 0≤M) (hr : 0<R) : CylinderOccupation B θ := by
  let f (p : SpatialPoint) := θ p.1 p.2.1 p.2.2*clippedDivergence B p.2
  have fm : Measurable f := S.measurable.mul ((clippedDivergence_cont B hM hr).measurable.comp measurable_snd)
  obtain ⟨K,bound⟩ := bounded_source_box B hM hr
  have F := box_borel_integrable B fm (K:=K) (fun φ hφ x hx z hz=>by
    have P := S.bounds φ hφ x hx z hz
    change |θ φ x z*clippedDivergence B (x,z)|≤K
    rw [abs_mul,abs_of_nonneg P.1]; exact (mul_le_mul_of_nonneg_right P.2 (abs_nonneg _)).trans
      (by simpa only [one_mul] using bound x hx z hz))
  let g (p : SpatialPoint) := θ p.1 p.2.1 p.2.2*cylinderDivergence M R p.2.1 p.2.2
  have E : boxEq B f g := by
    intro φ hφ x hx z hz; simp only [f,g,clippedDivergence,boxClip_fixed hx,boxClip_fixed hz]
  have G := F.congr E
  exact ⟨fun φ hφ=>⟨S.bounds φ hφ,G.column φ hφ,G.ray φ hφ⟩,G.angular.sub intervalIntegrable_const⟩

theorem BorelOccupation.finiteMismatch {M R : ℝ} {B : ExteriorBox M R} {θ : ℝ→ℝ→ℝ→ℝ} (S : BorelOccupation B θ)
    (hM : 0≤M) (hr : 0<R) : FiniteMismatch B θ := by
  let g (p : SpatialPoint) : ℝ := if p.2.2≤clippedAltitude B p.2.1 then 1 else 0
  have gm : Measurable g := Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd)
    ((clippedAltitude_cont B hM hr).measurable.comp (measurable_fst.comp measurable_snd))) measurable_const measurable_const
  let f (p : SpatialPoint) := |θ p.1 p.2.1 p.2.2-g p|
  have fm : Measurable f := continuous_abs.measurable.comp (S.measurable.sub gm)
  let d (p : SpatialPoint) := layerMismatch M R (θ p.1) p.2.1 p.2.2
  have E : boxEq B f d := by
    intro φ hφ x hx z hz; simp only [f,d,g,layerMismatch,leafFill,clippedAltitude,boxClip_fixed hx]
  have F := box_borel_integrable B fm (K:=1) (by
    intro φ hφ x hx z hz; rw [E _ hφ _ hx _ hz]
    change |layerMismatch M R (θ φ) x z|≤1
    have H := layerMismatch_bound (M:=M) (R:=R) (S.bounds φ hφ x hx z hz)
    rw [abs_of_nonneg H.1]; exact H.2)
  have G := F.congr E
  exact ⟨G.column,G.ray,G.angular⟩

theorem borel_compact_stability {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    ∃c>0,∀θ : ℝ→ℝ→ℝ→ℝ,BorelOccupation B θ → BddAbove (fluxScores B θ) →
      c*(bulkMismatchMass B θ)^2≤relativeDualPerimeter B θ-2*π*leafAnnulusRayArea M R B.a B.b := by
  obtain ⟨c,p,H⟩ := universal_compact_stability B hM hr
  exact ⟨c,p,fun θ S fin=>H θ (S.finiteCalibration hM hr) (S.finiteMismatch hM hr) fin⟩

#print axioms borel_compact_stability
end AdS4CFT3.DiskThermal.BlackBrane
