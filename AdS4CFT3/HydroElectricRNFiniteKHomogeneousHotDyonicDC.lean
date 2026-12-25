import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalAnalytic
import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicAdmittance
/-!
# Homogeneous finite-magnetic-field DC Hall limit from the actual incoming mode

The exact magnetic source inverse removes the electric
Drude pole at every nonzero magnetic angle, with a finite
Hall conductance and zero dissipative DC conductivity.
This follows along arbitrary closed-causal complex paths,
not just imaginary frequency or a formal Taylor expansion.
The regularized denominator is C²s²+B²G(s)², and its zero
frequency value is strictly nonzero because the actual
unit static solution has G(0)=-γ.
-/
noncomputable section
set_option maxHeartbeats 350000
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open ExtremalLab

def hotDyonicDen (a:ℝ) (ha:0≤a) (hot:a<3) (c b:ℝ) (s:ℂ):ℂ:=
  (c:ℂ)^2*s^2+(b:ℂ)^2*(opticalGreen a ha hot s)^2
def hotDyonicLong (a:ℝ) (ha:0≤a) (hot:a<3) (c b:ℝ) (s:ℂ):ℂ:=
  -s*opticalGreen a ha hot s/hotDyonicDen a ha hot c b s
def hotDyonicHall (a:ℝ) (ha:0≤a) (hot:a<3) (c b:ℝ) (s:ℂ):ℂ:=
  (c:ℂ)*(b:ℂ)*(s^2-(opticalGreen a ha hot s)^2)/hotDyonicDen a ha hot c b s

lemma actual_hot_dyonic_homogeneous_no_pole {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0) {s:ℂ} (S:s∈closedRight):
    hotDyonicDen a ha.le hot c b s≠0:=by
  by_cases h:s=0
  · subst s
    have G0:opticalGreen a ha.le hot 0≠0:=by
      rw [actual_optical_green_static ha.le hot]
      exact neg_ne_zero.mpr (ofReal_ne_zero.mpr (show HomogeneousStatic.gamma a≠0 by
        unfold HomogeneousStatic.gamma; positivity))
    simpa [hotDyonicDen] using mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr b0)) (pow_ne_zero 2 G0)
  · have p:=actual_optical_sigma_positive ha hot S h
    have ne:=ext_lab_den_nonzero p p angle
    have D:hotDyonicDen a ha.le hot c b s=s^2*labDen (opticalSigma a ha.le hot s) (opticalSigma a ha.le hot s) c b:=by
      unfold hotDyonicDen labDen opticalSigma
      field_simp [h] <;>ring
    rw [D]
    exact mul_ne_zero (pow_ne_zero 2 h) ne

theorem actual_hot_dyonic_homogeneous_magnetic_response {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0) {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    hotDyonicLong a ha.le hot c b s=opticalSigma a ha.le hot s/labDen
      (opticalSigma a ha.le hot s) (opticalSigma a ha.le hot s) c b∧
    hotDyonicHall a ha.le hot c b s=labHall
      (opticalSigma a ha.le hot s) (opticalSigma a ha.le hot s) c b:=by
  have d:=actual_hot_dyonic_homogeneous_no_pole ha hot angle b0 S
  have p:=actual_optical_sigma_positive ha hot S s0
  have D:=ext_lab_den_nonzero p p angle
  have E:hotDyonicDen a ha.le hot c b s=s^2*labDen (opticalSigma a ha.le hot s) (opticalSigma a ha.le hot s) c b:=by
    unfold hotDyonicDen labDen opticalSigma
    field_simp [s0] <;>ring
  constructor
  · unfold hotDyonicLong
    rw [E]
    unfold opticalSigma
    field_simp [s0] <;>ring
  · unfold hotDyonicHall labHall
    rw [E]
    unfold opticalSigma
    field_simp [s0] <;>ring

theorem actual_hot_dyonic_homogeneous_continuous {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0):
    ContinuousOn (hotDyonicLong a ha.le hot c b) closedRight∧
      ContinuousOn (hotDyonicHall a ha.le hot c b) closedRight:=by
  have G:ContinuousOn (opticalGreen a ha.le hot) closedRight:=(actual_optical_green_regular ha.le hot).1
  have S:ContinuousOn (fun s:ℂ=>s) closedRight:=continuousOn_id
  have D:ContinuousOn (hotDyonicDen a ha.le hot c b) closedRight:=
    ((S.pow 2).const_mul ((c:ℂ)^2)).add ((G.pow 2).const_mul ((b:ℂ)^2))
  have N:∀s∈closedRight,hotDyonicDen a ha.le hot c b s≠0:=
    fun s S=>actual_hot_dyonic_homogeneous_no_pole ha hot angle b0 S
  exact ⟨(S.neg.mul G).div D N,(((S.pow 2).sub (G.pow 2)).const_mul ((c:ℂ)*(b:ℂ))).div D N⟩

theorem actual_hot_dyonic_homogeneous_Hall_DC {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0):
    Tendsto (hotDyonicLong a ha.le hot c b) (𝓝[closedRight] 0) (𝓝 0)∧
      Tendsto (hotDyonicHall a ha.le hot c b) (𝓝[closedRight] 0) (𝓝 (-(c:ℂ)/(b:ℂ))) :=by
  obtain ⟨L,H⟩:=actual_hot_dyonic_homogeneous_continuous ha hot angle b0
  have Z:(0:ℂ)∈closedRight:=by simp [closedRight]
  have P:=L 0 Z
  have Q:=H 0 Z
  have l:hotDyonicLong a ha.le hot c b 0=0:=by simp [hotDyonicLong]
  have g:opticalGreen a ha.le hot 0≠0:=by
    rw [actual_optical_green_static ha.le hot]
    exact neg_ne_zero.mpr (ofReal_ne_zero.mpr (show HomogeneousStatic.gamma a≠0 by
      unfold HomogeneousStatic.gamma; positivity))
  have h:hotDyonicHall a ha.le hot c b 0=-(c:ℂ)/(b:ℂ):=by
    unfold hotDyonicHall hotDyonicDen
    simp only [zero_pow (by decide:2≠0),mul_zero,zero_add,zero_sub]
    field_simp [g,ofReal_ne_zero.mpr b0] <;>ring
  change Tendsto (hotDyonicLong a ha.le hot c b) (𝓝[closedRight] 0) (𝓝 (hotDyonicLong a ha.le hot c b 0)) at P
  change Tendsto (hotDyonicHall a ha.le hot c b) (𝓝[closedRight] 0) (𝓝 (hotDyonicHall a ha.le hot c b 0)) at Q
  rw [l] at P
  rw [h] at Q
  exact ⟨P,Q⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
