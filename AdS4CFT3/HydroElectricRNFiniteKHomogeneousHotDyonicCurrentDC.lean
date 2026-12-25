import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotDyonicMetricDC
/-!
# Actual magnetic homogeneous DC current for both metric drives

All current contact terms are retained at nonzero frequency.
For finite magnetic angle they vanish in the true DC limit,
while the two physical metric normals have their separate
finite response obtained in the predecessor module. This
gives the arbitrary-source DC electromagnetic Ward limit
of the exact hot finite-B laboratory source-to-bulk graph.
-/
noncomputable section
set_option maxHeartbeats 250000
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open ExtremalLab

def hotDyonicInvDen (a:ℝ) (ha:0≤a) (hot:a<3) (c b:ℝ) (s:ℂ):ℂ:=
  s^2/hotDyonicDen a ha hot c b s

lemma hot_dyonic_inv_den_identity {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    hotDyonicInvDen a ha.le hot c b s=(labDen (opticalSigma a ha.le hot s) (opticalSigma a ha.le hot s) c b)⁻¹:=by
  have D:hotDyonicDen a ha.le hot c b s=s^2*labDen (opticalSigma a ha.le hot s)
      (opticalSigma a ha.le hot s) c b:=by
    unfold hotDyonicDen labDen opticalSigma
    field_simp [s0] <;>ring
  unfold hotDyonicInvDen
  rw [D]
  have p:=actual_optical_sigma_positive ha hot S s0
  have d:=ext_lab_den_nonzero p p angle
  field_simp [s0,d]

lemma hot_dyonic_inv_den_dc {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0):
    Tendsto (hotDyonicInvDen a ha.le hot c b) (𝓝[closedRight] 0) (𝓝 0):=by
  have G:ContinuousOn (opticalGreen a ha.le hot) closedRight:=(actual_optical_green_regular ha.le hot).1
  have S:ContinuousOn (fun s:ℂ=>s) closedRight:=continuousOn_id
  have D:ContinuousOn (hotDyonicDen a ha.le hot c b) closedRight:=
    ((S.pow 2).const_mul ((c:ℂ)^2)).add ((G.pow 2).const_mul ((b:ℂ)^2))
  have N:∀s∈closedRight,hotDyonicDen a ha.le hot c b s≠0:=fun _ W=>actual_hot_dyonic_homogeneous_no_pole ha hot angle b0 W
  have C:ContinuousOn (hotDyonicInvDen a ha.le hot c b) closedRight:=(S.pow 2).div D N
  have E:ContinuousWithinAt (hotDyonicInvDen a ha.le hot c b) closedRight 0:=C 0 (by simp [closedRight])
  have T:=E.tendsto
  have V:hotDyonicInvDen a ha.le hot c b 0=0:=by simp [hotDyonicInvDen]
  rw [V] at T
  exact T

theorem actual_hot_dyonic_arbitrary_metric_current_DC {a μ:ℝ} (ha:0<a) (hot:a<3)
    {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (Bx By ex ey:ℂ):
    let V:=-(μ:ℂ)
    let Jx:=fun s=>let σ:=opticalSigma a ha.le hot s
      let D:=labDen σ σ c b
      σ/D*ex+labHall σ σ c b*ey+(c:ℂ)*V/D*Bx-(b:ℂ)*σ*V/D*By
    let Jy:=fun s=>let σ:=opticalSigma a ha.le hot s
      let D:=labDen σ σ c b
      σ/D*ey-labHall σ σ c b*ex+(b:ℂ)*σ*V/D*Bx+(c:ℂ)*V/D*By
    Tendsto Jx (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 (-(c:ℂ)/(b:ℂ)*ey))∧
    Tendsto Jy (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 ((c:ℂ)/(b:ℂ)*ex)):=by
  let V:=-(μ:ℂ)
  obtain ⟨L,H⟩:=actual_hot_dyonic_homogeneous_Hall_DC ha hot angle b0
  have D:=hot_dyonic_inv_den_dc ha hot angle b0
  have K:𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0≤𝓝[closedRight] 0:=nhdsWithin_mono _ inter_subset_left
  have LX:=(((L.mul_const ex).add (H.mul_const ey)).add (D.const_mul ((c:ℂ)*V*Bx))).sub
    (L.const_mul ((b:ℂ)*V*By))
  have LY:=(((L.mul_const ey).sub (H.mul_const ex)).add (L.const_mul ((b:ℂ)*V*Bx))).add
    (D.const_mul ((c:ℂ)*V*By))
  simp only [zero_mul,mul_zero,zero_add,add_zero,sub_zero] at LX LY
  have LY0:=LY.mono_left K
  have LX0:=LX.mono_left K
  refine ⟨LX0.congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s J
    have s0:s≠0:=by simpa using J.2
    obtain ⟨A,B⟩:=actual_hot_dyonic_homogeneous_magnetic_response ha hot angle b0 J.1 s0
    have E:=hot_dyonic_inv_den_identity ha hot angle J.1 s0
    dsimp only
    rw [A,B,E]
    ring
  · have E:0-(-(c:ℂ)/(b:ℂ)*ex)=(c:ℂ)/(b:ℂ)*ex:=by ring
    rw [E] at LY0
    apply LY0.congr'
    filter_upwards [self_mem_nhdsWithin] with s J
    have s0:s≠0:=by simpa using J.2
    obtain ⟨A,B⟩:=actual_hot_dyonic_homogeneous_magnetic_response ha hot angle b0 J.1 s0
    have D':=hot_dyonic_inv_den_identity ha hot angle J.1 s0
    dsimp only
    rw [A,B,D']
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
