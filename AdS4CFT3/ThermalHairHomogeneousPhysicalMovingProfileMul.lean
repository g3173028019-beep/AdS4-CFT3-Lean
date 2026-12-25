import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfileLinear

/-! # Multiplication of finite moving compact UV profiles preserves the ordinary first jet

Bounded profile values have their genuine compact terminal
limits. The actual weighted frozen radial derivative of a
product is u times the product rule, and each differentiated
factor has vanishing weighted rate. Thus products of the
finite renormalized physical UV profiles preserve exactly
the Banach and radial-motion hypotheses needed for the
ordinary energy variation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem frozenPhysicalCompactProfile_uv
    (Q:C(PhysicalCompactInterval,ℂ)):
    Tendsto (frozenPhysicalCompactProfile Q) (𝓝[>](0:ℝ)) (𝓝 (Q physicalCompactUV)):=
  (Q.continuous.continuousAt.comp clampedPhysicalCompactCoordinate_continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds

namespace PhysicalMovingProfilePath
variable {t:ℝ}

def mul (B C:PhysicalMovingProfilePath t):PhysicalMovingProfilePath t where
  path:=fun s=>B.path s*C.path s
  jet:=B.jet*C.path t+B.path t*C.jet
  parameter:=B.parameter.fun_mul C.parameter
  radial:=fun u U=>(B.radial u U).mul (C.radial u U)
  rate:=by
    have B0:=frozenPhysicalCompactProfile_uv (B.path t)
    have C0:=frozenPhysicalCompactProfile_uv (C.path t)
    have T:=(B.rate.mul C0).add (B0.mul C.rate)
    simp only [zero_mul,mul_zero,add_zero] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin,Iio_mem_nhds (by norm_num:(0:ℝ)<1)|>mem_nhdsWithin_of_mem_nhds]
      with u up uh
    have J:=((B.radial u ⟨up,uh⟩).hasDerivAt.mul (C.radial u ⟨up,uh⟩).hasDerivAt).deriv
    symm
    change u • deriv (frozenPhysicalCompactProfile (B.path t)*frozenPhysicalCompactProfile (C.path t)) u=_
    rw [J]
    simp only [Complex.real_smul]
    ring

theorem mul_terminal (B C:PhysicalMovingProfilePath t) (s:ℝ):
    (B.mul C).terminal s=B.terminal s*C.terminal s:=rfl

end PhysicalMovingProfilePath

#print axioms PhysicalMovingProfilePath.mul
end AdS4CFT3.Scalar.Thermal.Homogeneous
