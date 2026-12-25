import AdS4CFT3.ThermalHairHomogeneousStaticForcedOptical
import AdS4CFT3.ThermalHairHomogeneousPhysicalBFEulerSystem

/-!
# Actual forced BF Euler system for the independent static thermal charge

The homogeneous BF Euler variables X=√r ψ and
N=r√r η/S+X/2 retain the genuine kinetic relation r X'=N.
The independent metric charge adds exactly
    N'=(A N+B X)/r+√r Q/S
where Q=2J(rp)' and B is the true BF-deformed homogeneous
potential at z=0. This identifies the physical near-boundary
source that must be integrated when extracting the static
thermal response; it is not an extra homogeneous solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def actualStaticBFDrive (P:PhysicalWeylProblem) (J:ℂ) (r:ℝ):ℂ:=
  (Real.sqrt r:ℂ)/(P.s r:ℂ)*actualStaticThermalLoad P J r

theorem actual_static_forced_BF_euler_rows {P:PhysicalWeylProblem} (B:WeylBackground P)
    {J:ℂ} {ψ η:ℝ→ℂ}
    (H:ForcedRealOpticalRows P.R P.s (actualHomogeneousPotential P) (actualStaticThermalLoad P J) ψ η)
    {r:ℝ} (hr:P.R<r):
    let X:=homogeneousBFValue ψ
    let N:=homogeneousBFNormal P.s ψ η
    HasDerivAt X (N r/(r:ℂ)) r∧
      HasDerivAt N (((homogeneousBFDrift P r:ℂ)*N r+homogeneousBFMassRow P 0 r*X r)/(r:ℂ)+actualStaticBFDrive P J r) r:=by
  let X:=homogeneousBFValue ψ
  let N:=homogeneousBFNormal P.s ψ η
  have rp:=B.exterior.radius.trans hr
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have sn:(P.s r:ℂ)≠0:=B.geom.nonzeroSpeed r hr
  have sqrtp:=Real.sqrt_pos.mpr rp
  have srn:(Real.sqrt r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr sqrtp.ne'
  have sq:(Real.sqrt r:ℂ)^2=(r:ℂ):=by exact_mod_cast Real.sq_sqrt rp.le
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have S:HasDerivAt (fun t:ℝ=>(P.s t:ℂ)) (deriv (realLift P.s) r) r:=
    (B.geom.speed r hr).differentiableAt.hasDerivAt
  have sqrtJ:HasDerivAt (fun t:ℝ=>(Real.sqrt t:ℂ)) (1/(2*(Real.sqrt r:ℂ))) r:=by
    simpa only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat] using
      (Real.hasDerivAt_sqrt rp.ne').ofReal_comp
  have Xj:HasDerivAt X (N r/(r:ℂ)) r:=by
    apply (sqrtJ.fun_mul (H.field r hr)).congr_deriv
    unfold N homogeneousBFNormal homogeneousBFValue
    rw [←sq]
    field_simp [srn,sn] <;> ring
  refine ⟨Xj,?_⟩
  have A:=((I.fun_mul sqrtJ).div S sn)
  have D:HasDerivAt N _ r:=((A.fun_mul (H.normal r hr)).fun_add (Xj.div_const 2))
  apply D.congr_deriv
  rw [actual_homogeneous_euler_drift_readout B hr,actual_homogeneous_euler_mass_readout B hr (0:ℂ)]
  unfold N homogeneousBFNormal homogeneousBFValue actualStaticBFDrive
  simp only [Pi.div_apply,zero_pow (by norm_num:2≠0),zero_add]
  rw [←sq]
  field_simp [srn,sn] <;> ring

#print axioms actual_static_forced_BF_euler_rows
end AdS4CFT3.Scalar.Thermal.Homogeneous
