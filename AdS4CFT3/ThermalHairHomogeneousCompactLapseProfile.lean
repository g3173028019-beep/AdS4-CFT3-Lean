import AdS4CFT3.ThermalHairHomogeneousCompactGravityProfileConstruction
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The genuine compact lapse profile from the compact χ profile

The true lapse is D=exp(−χ), not an independently
assigned profile. The commutative Banach algebra of
continuous compact complex-valued profiles has a
differentiable exponential, and evaluation commutes
with that exponential. Thus a first-order compact χ
profile supplies the actual D profile needed in the
constructed Hawking gravity, with no independent
parameter differentiability assumption for D.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem compactProfile_exponential_apply (Q:C(PhysicalCompactInterval,ℂ))
    (u:PhysicalCompactInterval):
    NormedSpace.exp Q u=Complex.exp (Q u):=by
  let E:=ContinuousMap.evalAlgHom ℝ ℂ u
  have C:Continuous E:=(ContinuousMap.evalCLM ℝ u : C(PhysicalCompactInterval,ℂ)→L[ℝ]ℂ).continuous
  have H:=NormedSpace.map_exp E C Q
  change NormedSpace.exp Q u=NormedSpace.exp (Q u) at H
  rw [←Complex.exp_eq_exp_ℂ] at H
  exact H

def compactLapsePath (χ:ℝ→C(PhysicalCompactInterval,ℂ)) (s:ℝ):C(PhysicalCompactInterval,ℂ):=
  NormedSpace.exp (-(χ s))

theorem compactLapsePath_differentiable
    {χ:ℝ→C(PhysicalCompactInterval,ℂ)} {t:ℝ}
    (D:DifferentiableAt ℝ χ t):
    DifferentiableAt ℝ (compactLapsePath χ) t:=
  (hasFDerivAt_exp (𝕂:=ℝ) (x:= -(χ t))).differentiableAt.comp t D.neg

theorem CompactHorizonBandProfile.actual_lapse_profile
    {t:ℝ} {χ:ℝ→ℝ→ℝ} (Q:CompactHorizonBandProfile t χ):
    ∃D:CompactHorizonBandProfile t (fun s u=>Real.exp (-(χ s u))),
      D.path=compactLapsePath Q.path:=by
  have P:=compactLapsePath_differentiable Q.parameter.differentiableAt
  have H:∀ᶠ s in 𝓝 t,∀u∈Icc (1/4:ℝ) 1,
      compactLapsePath Q.path s (clampedPhysicalCompactCoordinate u)=
        (Real.exp (-(χ s u)):ℂ):=by
    filter_upwards [Q.represents] with s E u U
    unfold compactLapsePath
    rw [compactProfile_exponential_apply]
    change Complex.exp (-(Q.path s (clampedPhysicalCompactCoordinate u)))=_
    rw [E u U,←Complex.ofReal_neg,←Complex.ofReal_exp]
  exact ⟨⟨_,_,P.hasDerivAt,H⟩,rfl⟩

#print axioms CompactHorizonBandProfile.actual_lapse_profile
end AdS4CFT3.Scalar.Thermal.Homogeneous
