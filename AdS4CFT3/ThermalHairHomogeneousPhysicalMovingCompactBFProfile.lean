import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingCompactProfile
import AdS4CFT3.ThermalHairHomogeneousMovingCompactBFProfileDerivative

/-! # Genuine physical strong BF parameter pair in the actual moving compact coordinate

The old compact-BF branch uses u=(R(s)/r)², not a fixed
coordinate when the horizon radius changes. The actual finite
value and logarithmic normal profiles must be differentiated
at this moving compact argument. Banach profile derivatives and
vanishing u-weighted frozen-profile spatial derivatives give the
full strong fixed-areal-radius BF parameter pair. No separate
joint C² nonconstant areal chart is presumed by this analytic
endpoint theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem physical_moving_compact_strong_BF_parameter_pair
    {R:ℝ→ℝ} {t δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t)
    {L:ℝ→ℂ} {α:ℝ→ℂ} {α1:ℂ} {X N:ℝ→ℝ→ℂ}
    {B C:ℝ→C(PhysicalCompactInterval,ℂ)} {B1 C1:C(PhysicalCompactInterval,ℂ)}
    (A:HasDerivAt α α1 t) (Db:HasDerivAt B B1 t) (Dc:HasDerivAt C C1 t)
    (zero:∀ᶠ s in 𝓝 t,C s physicalCompactUV=0)
    (ne:∀ᶠ r in atTop,L r≠0)
    (Bs:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (frozenPhysicalCompactProfile (B t)) u)
    (Cs:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (frozenPhysicalCompactProfile (C t)) u)
    (Br:Tendsto (fun u:ℝ=>u • deriv (frozenPhysicalCompactProfile (B t)) u) (𝓝[>](0:ℝ)) (𝓝 0))
    (Cr:Tendsto (fun u:ℝ=>u • deriv (frozenPhysicalCompactProfile (C t)) u) (𝓝[>](0:ℝ)) (𝓝 0))
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,X s r=α s*L r+B s (movingPhysicalCompactCoordinate R s r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,L r*(N s r-α s)=C s (movingPhysicalCompactCoordinate R s r)):
    HasDerivAt (fun s=>B s physicalCompactUV) (B1 physicalCompactUV) t∧
      Tendsto (fun r=>deriv (fun s=>X s r) t-α1*L r) atTop (𝓝 (B1 physicalCompactUV))∧
      Tendsto (fun r=>L r*(deriv (fun s=>N s r) t-α1)) atTop (𝓝 0):=by
  obtain ⟨mB,Bj,B0⟩:=physical_moving_frozen_profile_jets D Rp (B t) Bs Br
  obtain ⟨mC,Cj,C0⟩:=physical_moving_frozen_profile_jets D Rp (C t) Cs Cr
  exact moving_strong_BF_parameter_pair (movingPhysicalCompactCoordinate_UV Rp) A Db Dc zero ne
    (Eventually.of_forall fun _=>movingPhysicalCompactCoordinate_parameter_continuous D.continuousAt)
    Bj Cj B0 C0 Xeq Neq

#print axioms physical_moving_compact_strong_BF_parameter_pair
end AdS4CFT3.Scalar.Thermal.Homogeneous
