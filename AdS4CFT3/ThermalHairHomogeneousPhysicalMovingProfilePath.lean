import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingCompactProfile

/-! # Genuine parameter-differentiable moving compact profile data

Store the actual continuous profile path and its Banach derivative
alongside the frozen radial smoothness and the exact weighted
motion-rate condition. The actual finite cutoff representation is
kept separately, so this record does not assume any physical equation
or thermodynamic response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

structure PhysicalMovingProfilePath (t:ℝ) where
  path : ℝ→C(PhysicalCompactInterval,ℂ)
  jet : C(PhysicalCompactInterval,ℂ)
  parameter : HasDerivAt path jet t
  radial : ∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (frozenPhysicalCompactProfile (path t)) u
  rate : Tendsto (fun u:ℝ=>u • deriv (frozenPhysicalCompactProfile (path t)) u)
    (𝓝[>](0:ℝ)) (𝓝 0)

namespace PhysicalMovingProfilePath
variable {t:ℝ} (Q:PhysicalMovingProfilePath t)
def terminal (s:ℝ):ℂ:=Q.path s physicalCompactUV
theorem terminal_jet:HasDerivAt Q.terminal (Q.jet physicalCompactUV) t:=
  fixed_BF_profile_evaluation_jet Q.parameter _
end PhysicalMovingProfilePath

#print axioms PhysicalMovingProfilePath.terminal_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
