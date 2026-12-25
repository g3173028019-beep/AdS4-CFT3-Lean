import AdS4CFT3.ThermalQuotientFirstPath
import AdS4CFT3.ThermalHairHomogeneousGenuineQuotientPhysicalWeights

/-! # Historical QHairPath supplies the genuine weighted-profile adapter

The old solved original free-quotient compact path already
provides the scalar qPVC, physical scaled mass qPMC, and
normalized compact H/A factors. Bind their exact solution
identities to the new full-exterior weighted envelope theorem.
The logarithmic marginal reference has qLogSlope∈[1/2,3/4],
qRed+log u/2→3log2 and true qStatic=u^(3/4)qRed.
Thus the actual historical QHairPath near bald yields physical
weighted convergence without accepting an independent geometric
smallness premise. This original-name connector retains its
deep historical import closure separately from the independently
verified new weighted envelope and physical stability cores.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open scoped Topology

def originalQuotientKGReadout:QSY→L[ℝ]QProfile:=
  ((-2:ℝ) • qZOp).comp (ContinuousLinearMap.fst ℝ QProfile QProfile)

def originalQuotientHCorrection:QSY→L[ℝ]QProfile:=
  qIGOp.comp originalQuotientKGReadout

def originalQuotientACorrection:QSY→L[ℝ]QProfile:=
  (ContinuousLinearMap.mul ℝ QProfile qAP).comp originalQuotientKGReadout

theorem original_quotient_H_readout (a:ℝ) (y:QSY):
    quotientNormalizedH originalQuotientHCorrection a y=qHSection (a^2,y):=by
  rfl

theorem original_quotient_A_readout (a:ℝ) (y:QSY):
    quotientNormalizedA originalQuotientHCorrection originalQuotientACorrection a y=qASection (a^2,y):=by
  rfl

theorem original_free_quotient_raw_weighted_profile_path
    {h γ b:ℝ} {R a c:ℝ→ℝ} {y:ℝ→QSY} (P:QHairPath h γ R a c y b):
    ∀ᶠ s in 𝓝 b,GenuineQuotientWeightedBranchData γ R a y
      originalQuotientHCorrection originalQuotientACorrection
      (ContinuousLinearMap.snd ℝ QProfile QProfile)
      qRed qLogSlope qStatic (deriv qStatic) (qPMC h γ R a c y) (qPVC a y) s:=by
  filter_upwards [P.eqn] with s eqn
  constructor
  · intro u U
    exact (qFromRatio_jet (qHairH_reg (a s) (y s).1) ⟨U.1,U.2.le⟩).differentiableAt
  · intro u U
    let e:QInterval:=⟨u,Ioc_subset_Icc_self U⟩
    rw [original_quotient_H_readout,quotient_weight_profile_value_readout _ e.2]
    change qStatic u*(a s*qHExt ((a s)^2) (y s).1 e)=a s*qStatic u*qHSection ((a s)^2,y s) e
    rw [qHExt_evaluate ((a s)^2) (y s) e]
    ring
  · intro u U
    let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩
    rw [original_quotient_A_readout,quotient_weight_profile_value_readout _ e.2]
    change deriv (qFromRatio (qHairH (a s) (y s).1)) u=
      a s*deriv qStatic u*qASection ((a s)^2,y s) e
    rw [(qFromRatio_jet (qHairH_reg _ _) ⟨U.1,U.2.le⟩).deriv,
      show qDerivativeRatio _ _ u=_ from qHairA_evaluate (a s) (y s) e]
    ring
  · intro u U
    let e:QInterval:=⟨u,Ioc_subset_Icc_self U⟩
    rw [original_quotient_H_readout,quotient_weight_profile_value_readout _ e.2,
      quotient_weight_profile_value_readout _ e.2]
    unfold qPMC qPM0 qPVC qVacMass
    rw [qFree_mass_value h γ (a s) (c s) eqn.1 U]
    change (R s)^3/2-R s/2+(R s)^3*((1-u)*(a s)^2*((a s)^2*(y s).2 e-
      γ*qRed u^2*qLogSlope u*qHSection ((a s)^2,y s) e^2))=_
    ring

theorem original_free_quotient_reference_log_slope
    {u:ℝ} (U:u∈Ioc (0:ℝ) 1):
    deriv qStatic u=qLogSlope u*qStatic u/u:=by
  unfold qLogSlope
  field_simp [U.1.ne',(qStatic_pos U.1).ne']

theorem original_free_quotient_actual_weighted_proximity
    {h γ b:ℝ} (hp:0≤h) (gp:0≤γ)
    {R a c:ℝ→ℝ} {y:ℝ→QSY} (P:QHairPath h γ R a c y b)
    (r1:Tendsto R (𝓝 b) (𝓝 1)) (a0:Tendsto a (𝓝 b) (𝓝 0)):
    ∃Δ:ℝ→ℝ,Tendsto Δ (𝓝 b) (𝓝 0)∧
      ∀ᶠ s in 𝓝 b,0≤Δ s∧∀r>R s,
        |(legacyCompactChart R (qPMC h γ R a c y)) (s,r)/r|≤Δ s∧
        |(legacyCompactChart R (qPVC a y)) (s,r)|≤Δ s∧
        |r^2*deriv (qBFFamilySlice (legacyCompactChart R (qPVC a y)) s) r|≤Δ s∧
        |r*qBFQuarticForce h ((legacyCompactChart R (qPVC a y)) (s,r))|≤Δ s:=by
  have C:ContinuousOn qRed (Ioc (0:ℝ) 1):=fun u U=>(qRed_diff U.1).continuousAt.continuousWithinAt
  have L:∀u∈Ioc (0:ℝ) 1,|qLogSlope u|≤3/4:=by
    intro u U
    have B:=qLogSlope_bounds U.1
    rw [abs_of_nonneg (by linarith [B.1])]
    exact B.2
  exact genuine_quotient_branch_physical_weighted_smallness gp hp (by norm_num) r1 a0 P.yd.continuousAt
    originalQuotientHCorrection originalQuotientACorrection (ContinuousLinearMap.snd ℝ QProfile QProfile)
    C qRed_trace L (fun _ _=>rfl) (fun _ U=>original_free_quotient_reference_log_slope U)
    (original_free_quotient_raw_weighted_profile_path P)

#print axioms original_free_quotient_raw_weighted_profile_path
#print axioms original_free_quotient_actual_weighted_proximity
end AdS4CFT3.Scalar.Thermal.Homogeneous
