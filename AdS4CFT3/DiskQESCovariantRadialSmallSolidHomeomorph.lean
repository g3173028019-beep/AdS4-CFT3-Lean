import AdS4CFT3.DiskQESCovariantRadialSmallHomologyRegion

/-! # Actual spatial homology solid is the image of the unit half ball

The true physical spatial disk cap bounds a concrete compact
solid. Its topology is established without an assumed cap
cycle: the actual strictly monotone global depth and positive
radial scale give a literal homeomorphism of the three real
spatial coordinates, taking the standard upper unit half ball
onto the constructed actual solid. The same map identifies
the base and cap side with their actual spatial shapes.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def unitSpatialHalfBall : Set SolidPoint :=
  {p|0≤solidDepth p ∧ solidRadiusSq p+(solidDepth p)^2≤1}

def SmallActualCovariantRadialSolution.spatialRadialScale {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u t : ℝ):ℝ:=exp (u+S.height t)

theorem SmallActualCovariantRadialSolution.spatial_radial_scale_pos {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u t : ℝ):
    0<S.spatialRadialScale u t:=exp_pos _

theorem SmallActualCovariantRadialSolution.spatial_radial_scale_continuous {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    Continuous (S.spatialRadialScale u) :=
  Real.continuous_exp.comp (continuous_const.add (radial_closed_height_extension_continuous _))

def SmallActualCovariantRadialSolution.spatialSolidMap {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) (p : SolidPoint):SolidPoint:=
  (S.spatialRadialScale u p.2.2*p.1,S.spatialRadialScale u p.2.2*p.2.1,exp u*S.globalDepth p.2.2)

def SmallActualCovariantRadialSolution.spatialSolidInverse {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) (p : SolidPoint):SolidPoint:=
  let t:=S.scaledDepthInverse u p.2.2
  (p.1/S.spatialRadialScale u t,p.2.1/S.spatialRadialScale u t,t)

theorem SmallActualCovariantRadialSolution.global_scaled_inverse_apply {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u t : ℝ):
    S.scaledDepthInverse u (exp u*S.globalDepth t)=t := by
  unfold SmallActualCovariantRadialSolution.scaledDepthInverse
  rw [show exp u*S.globalDepth t/exp u=S.globalDepth t by field_simp [(exp_pos u).ne'],
    ←S.global_depth_iso_apply]
  exact S.globalDepthIso.symm_apply_apply t

theorem SmallActualCovariantRadialSolution.global_scaled_depth_inverse_apply {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u z : ℝ):
    exp u*S.globalDepth (S.scaledDepthInverse u z)=z := by
  unfold SmallActualCovariantRadialSolution.scaledDepthInverse
  rw [←S.global_depth_iso_apply,S.globalDepthIso.apply_symm_apply]
  field_simp [(exp_pos u).ne']

theorem SmallActualCovariantRadialSolution.spatial_solid_left_inverse {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    Function.LeftInverse (S.spatialSolidInverse u) (S.spatialSolidMap u) := by
  intro p
  unfold SmallActualCovariantRadialSolution.spatialSolidInverse SmallActualCovariantRadialSolution.spatialSolidMap
  dsimp only
  rw [S.global_scaled_inverse_apply]
  have E:∀x:ℝ,S.spatialRadialScale u p.2.2*x/S.spatialRadialScale u p.2.2=x:=by
    intro x
    field_simp [(S.spatial_radial_scale_pos _ _).ne']
  rw [E,E]

theorem SmallActualCovariantRadialSolution.spatial_solid_right_inverse {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    Function.RightInverse (S.spatialSolidInverse u) (S.spatialSolidMap u) := by
  intro p
  unfold SmallActualCovariantRadialSolution.spatialSolidMap SmallActualCovariantRadialSolution.spatialSolidInverse
  dsimp only
  rw [S.global_scaled_depth_inverse_apply]
  have E:∀x:ℝ,S.spatialRadialScale u (S.scaledDepthInverse u p.2.2)*
      (x/S.spatialRadialScale u (S.scaledDepthInverse u p.2.2))=x:=by
    intro x
    field_simp [(S.spatial_radial_scale_pos _ _).ne']
  rw [E,E]

def SmallActualCovariantRadialSolution.spatialSolidHomeomorph {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):SolidPoint≃ₜSolidPoint where
  toFun:=S.spatialSolidMap u
  invFun:=S.spatialSolidInverse u
  left_inv:=S.spatial_solid_left_inverse u
  right_inv:=S.spatial_solid_right_inverse u
  continuous_toFun:=by
    have C:Continuous (fun p:SolidPoint=>S.spatialRadialScale u p.2.2):=
      (S.spatial_radial_scale_continuous u).comp solidDepth_continuous
    have D:Continuous (fun p:SolidPoint=>S.globalDepth p.2.2):=S.global_depth_continuous.comp solidDepth_continuous
    exact (C.mul continuous_fst).prodMk
      ((C.mul (continuous_fst.comp continuous_snd)).prodMk (D.const_mul (exp u)))
  continuous_invFun:=by
    have T:Continuous (fun p:SolidPoint=>S.scaledDepthInverse u p.2.2):=
      S.globalDepthIso.symm.continuous.comp (solidDepth_continuous.div_const (exp u))
    have C:Continuous (fun p:SolidPoint=>S.spatialRadialScale u (S.scaledDepthInverse u p.2.2)):=
      (S.spatial_radial_scale_continuous u).comp T
    exact (continuous_fst.div C (fun p=>(S.spatial_radial_scale_pos _ _).ne')).prodMk
      (((continuous_fst.comp continuous_snd).div C (fun p=>(S.spatial_radial_scale_pos _ _).ne')).prodMk T)

theorem SmallActualCovariantRadialSolution.half_ball_depth_range (p : SolidPoint) (P : p∈unitSpatialHalfBall):
    solidDepth p∈Icc (0:ℝ) 1 := by
  refine ⟨P.1,?_⟩
  have E:solidRadiusSq p+(solidDepth p)^2≤1:=P.2
  nlinarith only [E,solidRadiusSq_nonneg p,P.1]

theorem SmallActualCovariantRadialSolution.mapped_half_ball_actual_solid {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {p : SolidPoint}:
    S.spatialSolidMap u p∈S.actualSpatialSolid u ↔ p∈unitSpatialHalfBall := by
  let t:=solidDepth p
  let σ:=S.spatialRadialScale u t
  have σ0:0<σ:=S.spatial_radial_scale_pos _ _
  have E:solidRadiusSq (S.spatialSolidMap u p)=σ^2*solidRadiusSq p:=by
    unfold SmallActualCovariantRadialSolution.spatialSolidMap solidRadiusSq σ t solidDepth
    dsimp;ring
  have F:solidDepth (S.spatialSolidMap u p)=exp u*S.globalDepth t:=rfl
  have Tiff:solidDepth (S.spatialSolidMap u p)∈Icc (0:ℝ) (S.axisHeight u) ↔ t∈Icc (0:ℝ) 1 := by
    constructor
    · intro T
      have Z:=S.scaled_depth_inverse_range u T
      rw [F,S.global_scaled_inverse_apply] at Z
      exact Z
    · intro T
      rw [F,S.global_depth_physical_eq T]
      have H:S.dimensionlessDepth t∈Icc (0:ℝ) (S.dimensionlessDepth 1):=by
        rw [←S.depth_range];exact ⟨t,T,rfl⟩
      exact ⟨mul_nonneg (exp_nonneg _) H.1,mul_le_mul_of_nonneg_left H.2 (exp_nonneg _)⟩
  have R: t∈Icc (0:ℝ) 1→(S.capRadiusAtDepth u (solidDepth (S.spatialSolidMap u p)))^2=σ^2*(1-t^2):=by
    intro T
    rw [F,S.global_depth_physical_eq T,S.cap_radius_actual_depth u T]
    unfold rho σ SmallActualCovariantRadialSolution.spatialRadialScale ang
    rw [mul_pow,sq_sqrt (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ T.1 T.2 2))]
  change (solidDepth (S.spatialSolidMap u p)∈Icc (0:ℝ) (S.axisHeight u) ∧
    solidRadiusSq (S.spatialSolidMap u p)≤(S.capRadiusAtDepth u (solidDepth (S.spatialSolidMap u p)))^2)↔_
  rw [Tiff,E]
  constructor
  · rintro ⟨T, P⟩
    rw [R T] at P
    have E0:solidRadiusSq p≤1-t^2:=(mul_le_mul_iff_right₀ (sq_pos_of_pos σ0)).mp P
    exact ⟨T.1,by change solidRadiusSq p+t^2≤1;linarith only [E0]⟩
  · intro P
    have T:=SmallActualCovariantRadialSolution.half_ball_depth_range p P
    refine ⟨T,?_⟩
    rw [R T]
    have E0:solidRadiusSq p+t^2≤1:=P.2
    exact mul_le_mul_of_nonneg_left (by linarith only [E0]) (sq_nonneg σ)

theorem SmallActualCovariantRadialSolution.spatial_homeomorph_maps_half_ball {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    S.spatialSolidHomeomorph u '' unitSpatialHalfBall=S.actualSpatialSolid u := by
  apply Subset.antisymm
  · rintro p ⟨q,Q,rfl⟩
    exact (S.mapped_half_ball_actual_solid u).mpr Q
  · intro p P
    refine ⟨(S.spatialSolidHomeomorph u).symm p,?_,(S.spatialSolidHomeomorph u).apply_symm_apply p⟩
    apply (S.mapped_half_ball_actual_solid u).mp
    change S.spatialSolidHomeomorph u ((S.spatialSolidHomeomorph u).symm p)∈S.actualSpatialSolid u
    rwa [(S.spatialSolidHomeomorph u).apply_symm_apply]

#print axioms SmallActualCovariantRadialSolution.spatial_homeomorph_maps_half_ball
end AdS4CFT3.DiskQES.Covariant
