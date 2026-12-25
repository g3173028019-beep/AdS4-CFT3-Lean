import AdS4CFT3.ThermalHairHomogeneousBaseUVInverseLogExtension
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfilePath

/-! # The base reciprocal BF logarithm is a genuine compact Banach profile

The real UV extension is continuous on the compact interval,
ordinary differentiable at every interior point, and has
vanishing weighted frozen radial derivative. Complexifying
it gives the physical square-log counterterm coefficient
profile, with an actual zero UV terminal. The arbitrary
finite-radius extension does not change the deep UV
reciprocal logarithm.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem baseUVInverseLog_continuousOn {a ε:ℝ} (ep:0<ε) (A:Real.log ε<a):
    ContinuousOn (baseUVInverseLog a ε) (Icc (0:ℝ) 1):=by
  intro x X
  rcases X.1.eq_or_lt with e|xp
  · subst x
    have H:ContinuousWithinAt (baseUVInverseLog a ε) (Ioi (0:ℝ)) 0:=by
      rw [ContinuousWithinAt,show baseUVInverseLog a ε 0=0 by simp [baseUVInverseLog]]
      exact baseUVInverseLog_limit ep
    exact (continuousWithinAt_Ioi_iff_Ici.mp H).mono Icc_subset_Ici_self
  · exact (baseUVInverseLog_differentiable ep A xp).continuousAt.continuousWithinAt

def baseUVInverseLogProfile {a ε:ℝ} (ep:0<ε) (A:Real.log ε<a):C(PhysicalCompactInterval,ℂ):=
  ⟨fun u=>(baseUVInverseLog a ε u.1:ℂ),
    Complex.continuous_ofReal.comp (baseUVInverseLog_continuousOn ep A).restrict⟩

theorem baseUVInverseLogProfile_apply {a ε u:ℝ} (ep:0<ε) (A:Real.log ε<a)
    (U:u∈Icc (0:ℝ) 1):
    baseUVInverseLogProfile ep A (clampedPhysicalCompactCoordinate u)=(baseUVInverseLog a ε u:ℂ):=by
  change (baseUVInverseLog a ε (max 0 (min u 1)):ℂ)=_
  rw [min_eq_left U.2,max_eq_right U.1]

theorem baseUVInverseLogProfile_uv {a ε:ℝ} (ep:0<ε) (A:Real.log ε<a):
    baseUVInverseLogProfile ep A physicalCompactUV=0:=by
  unfold physicalCompactUV
  rw [baseUVInverseLogProfile_apply ep A (by norm_num : (0:ℝ)∈Icc 0 1)]
  simp [baseUVInverseLog]

theorem frozen_baseUVInverseLogProfile_radial_jet {a ε u:ℝ}
    (ep:0<ε) (A:Real.log ε<a) (U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (frozenPhysicalCompactProfile (baseUVInverseLogProfile ep A))
      ((deriv (baseUVInverseLog a ε) u:ℝ):ℂ) u:=by
  apply ((baseUVInverseLog_differentiable ep A U.1).hasDerivAt.ofReal_comp).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds U] with x X
  exact baseUVInverseLogProfile_apply ep A (Ioo_subset_Icc_self X)

theorem frozen_baseUVInverseLogProfile_radial_rate {a ε:ℝ} (ep:0<ε) (A:Real.log ε<a):
    Tendsto (fun u=>u • deriv (frozenPhysicalCompactProfile (baseUVInverseLogProfile ep A)) u)
      (𝓝[>](0:ℝ)) (𝓝 0):=by
  have T:=Complex.continuous_ofReal.continuousAt.tendsto.comp (baseUVInverseLog_weighted_radial_limit ep A)
  rw [Complex.ofReal_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u up uh
  rw [(frozen_baseUVInverseLogProfile_radial_jet ep A ⟨up,uh⟩).deriv]
  simp only [Function.comp_apply,Complex.real_smul,Complex.ofReal_mul]

#print axioms frozen_baseUVInverseLogProfile_radial_jet
#print axioms frozen_baseUVInverseLogProfile_radial_rate
end AdS4CFT3.Scalar.Thermal.Homogeneous
