import AdS4CFT3.ThermalHairCharacteristicOperator
import AdS4CFT3.ThermalHairCharacteristicSlab

/-!
# Interior smoothness needed for time-slab Fubini, derived from C²

The regularity required to integrate the local conservation law is not
an extra condition on the energy itself. Ordinary joint C² of the
scalar, C¹ of the principal coefficient and continuity of the true
potential give all the required interior continuity, including that
of the mixed derivative in the energy-current work term.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R : ℝ} {D F U : ℝ→ℝ} {h : QBFArealChart→ℝ}

lemma qChar_mixed_cont {x : QBFArealChart} (C : ContDiffAt ℝ 2 h x) :
    ContinuousAt (fun y : QBFArealChart=>qBFMixedCoeff h y.1 y.2) x := by
  have J:ContDiffAt ℝ 1 (fderiv ℝ h) x:=C.fderiv_right (by norm_num)
  have K:ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ h)) x:=J.fderiv_right (by norm_num)
  let e : QBFArealChart:=(1,0)
  let f : QBFArealChart:=(0,1)
  exact ((ContinuousLinearMap.apply ℝ ℝ f).continuous.continuousAt.comp
    ((ContinuousLinearMap.apply ℝ (QBFArealChart→L[ℝ]ℝ) e).continuous.continuousAt.comp K.continuousAt))

lemma qChar_horizonExterior_open {x : QBFArealChart} (p : R<x.2) : ∀ᶠ y : QBFArealChart in 𝓝 x,R<y.2 :=
  continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds p)

lemma qChar_slice_r_reg {v r : ℝ} (p : R<r) (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r)) :
    DifferentiableAt ℝ (qBFFamilySlice h v) r ∧ DifferentiableAt ℝ (deriv (qBFFamilySlice h v)) r :=
  ⟨(qBFrad_slice_jet ((C v r p).differentiableAt (by norm_num))).differentiableAt,qBFslice_second_rad p (C v)⟩

lemma qChar_spatial_energy_cont (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r))
    (P : ∀ r,R<r → DifferentiableAt ℝ (qBFJacobiPrincipal D F) r) (Z : ContinuousOn U (Ioi R)) (v : ℝ) :
    ContinuousOn (qCharEnergyDensity D F U (qBFFamilySlice h) v) (Ioi R) := by
  intro r p
  obtain ⟨hu,hr⟩:=qChar_slice_r_reg p C (v:=v)
  have pc:=(P r p).continuousAt
  have uc:=Z.continuousAt (Ioi_mem_nhds p)
  exact (((pc.mul (hr.continuousAt.pow 2)).add (uc.mul (hu.continuousAt.pow 2))).div_const 2).continuousWithinAt

lemma qChar_time_outward_cont (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r))
    (P : ∀ r,R<r → DifferentiableAt ℝ (qBFJacobiPrincipal D F) r) {r : ℝ} (p : R<r) :
    Continuous (fun t=>qCharOutward D F (qBFFamilySlice h) (qBFParamPartial h) t r) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have G:=(qBFparam_slice_jet (qAdvSpatialFlux_diff (C v r p) (P r p))).continuousAt
  have V:=(qBFparam_slice_jet (qAdvVelocity_diff (C v r p))).continuousAt
  apply ((G.mul V).add ((V.pow 2).const_mul (r^2))).congr_of_eventuallyEq
  filter_upwards with t
  simp only [qCharOutward,qAdvFlux_slice (D:=D) (F:=F) (C t r p),qAdvVelocity,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]

lemma qChar_work_joint_cont (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r))
    (P : ∀ r,R<r → DifferentiableAt ℝ (qBFJacobiPrincipal D F) r) (Z : ContinuousOn U (Ioi R)) :
    ContinuousOn (Function.uncurry (qCharLocalWork D F U (qBFFamilySlice h) (qBFParamPartial h))) (univ ×ˢ Ioi R) := by
  intro x mem
  have p:R<x.2:=mem.2
  have G:=(qAdvSpatialFlux_diff (C x.1 x.2 p) (P x.2 p)).continuousAt
  have V:=(qAdvVelocity_diff (C x.1 x.2 p)).continuousAt
  have W:=(C x.1 x.2 p).continuousAt
  have Zr:=(Z.continuousAt (Ioi_mem_nhds p)).comp continuous_snd.continuousAt
  have I:=(G.mul (qChar_mixed_cont (C x.1 x.2 p))).add ((Zr.mul W).mul V)
  apply (I.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [qChar_horizonExterior_open p] with y q
  simp only [Function.uncurry,qCharLocalWork,qAdvFlux_slice (D:=D) (F:=F) (C y.1 y.2 q),
    (qBFpartial_r_of_s_jet (C y.1 y.2 q)).deriv,qAdvVelocity,qBFFamilySlice,
    Pi.add_apply,Pi.mul_apply,Function.comp_apply]

theorem qChar_slab_from_C2 (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r))
    (P : ∀ r,R<r → DifferentiableAt ℝ (qBFJacobiPrincipal D F) r) (Z : ContinuousOn U (Ioi R)) :
    QCharSlabRegular R D F U (qBFFamilySlice h) (qBFParamPartial h) :=
  ⟨qChar_spatial_energy_cont C P Z,fun _ p=>qChar_time_outward_cont C P p,qChar_work_joint_cont C P Z⟩

#print axioms qChar_slab_from_C2
end
end AdS4CFT3.Scalar.Thermal
