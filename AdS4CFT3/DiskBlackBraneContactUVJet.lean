import AdS4CFT3.DiskBlackBraneSectionSeparation
import AdS4CFT3.DiskBlackBraneUVRadiusCharge

/-!
# UV contact opening of internally tangent thermal disks

An initially tangent pair opens a positive bulk clearance with a universal
quadratic coefficient fixed by the two boundary curvatures. The cubic
term is state dependent, and is the difference of the two UV entanglement
charges in dimensional units. The expansion uses the same holographic
depth z in *both* disks and fixes proper radii r,R before taking z→0⁺.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def shapeCharge (m : ℝ) :=
  boundaryMomentum m (physicalDisk m).1 (physicalDisk m).2
def dimensionalShapeCharge (M R : ℝ) := shapeCharge (M*R^3)/(3*R^2)
def contactCurvature (r R : ℝ) := 1/(2*r)-1/(2*R)

theorem hemisphere_uv_cubic :
    Tendsto (fun t:ℝ=>(sqrt (1-t^2)-1+t^2/2)/t^3) (𝓝[>] 0) (𝓝 0) := by
  have T : Tendsto (fun t:ℝ=>sqrt (1-t^2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((uv_id.pow 2).const_sub 1).sqrt
  have A := uv_id.neg.div (((T.const_add 1).pow 2).const_mul 2) (by norm_num : (2:ℝ)*(1+1)^2 ≠ 0)
  rw [neg_zero,zero_div] at A
  apply A.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t h
  have sq := sq_sqrt (show 0≤1-t^2 from sub_nonneg.mpr (pow_le_one₀ h.1.le h.2.le))
  have sp := sqrt_nonneg (1-t^2)
  change -t/(2*(1+sqrt (1-t^2))^2)=_
  field_simp [h.1.ne',show 1+sqrt (1-t^2)≠0 by linarith only [sp]]
  linear_combination (norm := ring_nf) -(t^2+2*sqrt (1-t^2)+2)*sq

theorem radiusAtDepth_cubic_jet {m : ℝ} (hm : 0≤m) :
    Tendsto (fun t=>(radiusAtDepth m t-1+t^2/2)/t^3) (𝓝[>] (0:ℝ)) (𝓝 (shapeCharge m/3)) := by
  have H := (radius_uv_charge hm).add hemisphere_uv_cubic
  rw [add_zero] at H; apply H.congr'
  exact Eventually.of_forall (fun t=>by dsimp; ring)

theorem normalize_depth_uv {R : ℝ} (hr : 0<R) :
    Tendsto (fun z:ℝ=>z/R) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using uv_id.div_const R
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_pos hz hr

theorem transverseExtent_cubic_jet {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (fun z=>(transverseExtent M R z-R+z^2/(2*R))/z^3) (𝓝[>] (0:ℝ))
      (𝓝 (dimensionalShapeCharge M R)) := by
  have H := ((radiusAtDepth_cubic_jet (mul_nonneg hM (pow_nonneg hr.le 3))).comp (normalize_depth_uv hr)).div_const (R^2)
  convert H.congr' ?_ using 1
  · congr 1; unfold dimensionalShapeCharge; ring
  apply Eventually.of_forall
  intro z
  change ((radiusAtDepth (M*R^3) (z/R)-1+(z/R)^2/2)/(z/R)^3)/R^2=_
  unfold transverseExtent; by_cases h : z=0
  · simp [h]
  · field_simp [h,hr.ne'] <;> ring

theorem contactGap_cubic_jet {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    Tendsto (fun z=>(contactGap M r R z-(R-r)-contactCurvature r R*z^2)/z^3) (𝓝[>] (0:ℝ))
      (𝓝 (dimensionalShapeCharge M R-dimensionalShapeCharge M r)) := by
  apply ((transverseExtent_cubic_jet hM (hr.trans rR)).sub (transverseExtent_cubic_jet hM hr)).congr'
  apply Eventually.of_forall; intro z
  dsimp [contactGap,contactCurvature]; ring

theorem tangent_contact_opening {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    Tendsto (fun z=>(contactGap M r R z-(R-r))/z^2) (𝓝[>] (0:ℝ)) (𝓝 (contactCurvature r R)) := by
  have H := ((contactGap_cubic_jet hM hr rR).mul uv_id).add_const (contactCurvature r R)
  rw [mul_zero,zero_add] at H; apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0<z)
  change (_/z^3)*z+_=_
  field_simp [hz.ne'] <;> ring

theorem contactCurvature_pos {r R : ℝ} (hr : 0<r) (rR : r<R) : 0<contactCurvature r R := by
  unfold contactCurvature
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

#print axioms contactGap_cubic_jet
#print axioms tangent_contact_opening
end AdS4CFT3.DiskThermal.BlackBrane
