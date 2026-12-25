import AdS4CFT3.DiskQESCovariantRadialSmallSolidHomeomorph

/-! # Actual relative frontier in the constructed achronal slice

The explicit smooth ambient time graph is homeomorphic to
the three-dimensional spatial coordinate chart via projection.
Transport the concrete compact radial solid into that actual
slice. Its relative topological frontier is precisely the
actual cap image together with the physical boundary disk at
time zero. The lifted region is explicitly the homeomorphic
image of the ordinary unit upper half ball. This is a literal
compact topological homology-region witness in the verified
strictly achronal TimeGraph, rather than a separately assumed
spatial-homology label. It does not claim a proof of arbitrary
singular homology or a global maximin theorem.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

abbrev AmbientSlicePoint := ℝ×SolidPoint

def SmallActualCovariantRadialSolution.ambientSliceSet {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):Set AmbientSlicePoint:=
  {q|q.1=S.smoothAmbientVerticalTime u (solidDepth q.2)}

theorem SmallActualCovariantRadialSolution.smooth_ambient_time_continuous {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    Continuous (S.smoothAmbientVerticalTime u) :=
  continuous_iff_continuousAt.mpr fun z=>(S.smooth_ambient_vertical_derivative u z).continuousAt

def SmallActualCovariantRadialSolution.ambientSliceHomeomorph {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):SolidPoint≃ₜ(S.ambientSliceSet u) where
  toFun := fun p=>⟨(S.smoothAmbientVerticalTime u (solidDepth p),p),rfl⟩
  invFun := fun q=>q.1.2
  left_inv := fun _=>rfl
  right_inv := by
    intro q
    apply Subtype.ext
    change (S.smoothAmbientVerticalTime u (solidDepth q.1.2),q.1.2)=q.1
    exact Prod.ext q.2.symm rfl
  continuous_toFun :=
    (((S.smooth_ambient_time_continuous u).comp solidDepth_continuous).prodMk continuous_id).subtype_mk _
  continuous_invFun:=continuous_snd.comp continuous_subtype_val

def SmallActualCovariantRadialSolution.liftedHomologySolid {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):Set (S.ambientSliceSet u):=
  S.ambientSliceHomeomorph u '' S.actualSpatialSolid u

def SmallActualCovariantRadialSolution.liftedBoundaryDisk {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):Set (S.ambientSliceSet u):=
  S.ambientSliceHomeomorph u '' boundarySpatialDisk u

def SmallActualCovariantRadialSolution.liftedActualCap {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):Set (S.ambientSliceSet u):=
  S.ambientSliceHomeomorph u '' S.actualSpatialCap u

theorem SmallActualCovariantRadialSolution.lifted_solid_compact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    IsCompact (S.liftedHomologySolid u) :=
  (S.actual_spatial_solid_compact u).image (S.ambientSliceHomeomorph u).continuous

theorem SmallActualCovariantRadialSolution.lifted_solid_relative_frontier {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    frontier (S.liftedHomologySolid u)=S.liftedBoundaryDisk u∪S.liftedActualCap u := by
  unfold SmallActualCovariantRadialSolution.liftedHomologySolid SmallActualCovariantRadialSolution.liftedBoundaryDisk
    SmallActualCovariantRadialSolution.liftedActualCap
  rw [←(S.ambientSliceHomeomorph u).image_frontier,S.actual_spatial_solid_frontier,image_union]

theorem SmallActualCovariantRadialSolution.lifted_solid_homeomorphic_half_ball {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    ((S.spatialSolidHomeomorph u).trans (S.ambientSliceHomeomorph u)) '' unitSpatialHalfBall=S.liftedHomologySolid u := by
  unfold SmallActualCovariantRadialSolution.liftedHomologySolid
  change ((S.ambientSliceHomeomorph u) ∘ (S.spatialSolidHomeomorph u)) '' unitSpatialHalfBall=
    (S.ambientSliceHomeomorph u) '' S.actualSpatialSolid u
  calc
    _=(S.ambientSliceHomeomorph u) '' ((S.spatialSolidHomeomorph u) '' unitSpatialHalfBall):=by rw [image_image];rfl
    _=_:=by rw [S.spatial_homeomorph_maps_half_ball]

def eventTuple (X : Event):AmbientSlicePoint:=(X.time,spatialTriple X.spatial)

theorem SmallActualCovariantRadialSolution.lifted_cap_event_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    ((S.ambientSliceHomeomorph u) (spatialTriple (S.actualEvent u t φ).spatial)).1=
      eventTuple (S.actualEvent u t φ) :=
  congrArg eventTuple (S.ambient_lift_of_cap u T φ)

theorem SmallActualCovariantRadialSolution.lifted_actual_cap_set_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {q : S.ambientSliceSet u}:
    q∈S.liftedActualCap u↔∃t∈Icc (0:ℝ) 1,∃φ:ℝ,q.1=eventTuple (S.actualEvent u t φ) := by
  constructor
  · rintro ⟨p,⟨t,T,φ,rfl⟩,rfl⟩
    exact ⟨t,T,φ,S.lifted_cap_event_exact u T φ⟩
  · rintro ⟨t,T,φ,E⟩
    refine ⟨spatialTriple (S.actualEvent u t φ).spatial,⟨t,T,φ,rfl⟩,?_⟩
    apply Subtype.ext
    exact (S.lifted_cap_event_exact u T φ).trans E.symm

theorem SmallActualCovariantRadialSolution.lifted_base_boundary_time_zero {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {q : S.ambientSliceSet u}
    (Q : q∈S.liftedBoundaryDisk u): q.1.1=0 := by
  obtain ⟨p,P,rfl⟩:=Q
  change S.smoothAmbientVerticalTime u (solidDepth p)=0
  rw [P.1,S.smooth_ambient_boundary_time_zero u]

#print axioms SmallActualCovariantRadialSolution.lifted_solid_relative_frontier
#print axioms SmallActualCovariantRadialSolution.lifted_solid_homeomorphic_half_ball
end AdS4CFT3.DiskQES.Covariant
