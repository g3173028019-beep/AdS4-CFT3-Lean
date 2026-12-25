import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfilePath

/-! # Ordinary moving compact profile paths are closed under physical linear combinations

The UV value/normal/renormalized-energy profiles use ordinary
Banach parameter derivatives and the weighted frozen radial
rate u Q_u→0. Addition, subtraction and a differentiable
real scalar path preserve these exact conditions. This
constructs physical combinations such as the BF logarithmic
normal profile, not just their pointwise values.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

namespace PhysicalMovingProfilePath
variable {t:ℝ}

def add (B C:PhysicalMovingProfilePath t):PhysicalMovingProfilePath t where
  path:=fun s=>B.path s+C.path s
  jet:=B.jet+C.jet
  parameter:=B.parameter.add C.parameter
  radial:=fun u U=>(B.radial u U).add (C.radial u U)
  rate:=by
    have T:=B.rate.add C.rate
    rw [add_zero] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin,Iio_mem_nhds (by norm_num: (0:ℝ)<1) |> mem_nhdsWithin_of_mem_nhds] with u up uh
    have D:=((B.radial u ⟨up,uh⟩).hasDerivAt.add (C.radial u ⟨up,uh⟩).hasDerivAt).deriv
    symm
    change u • deriv (frozenPhysicalCompactProfile (B.path t)+frozenPhysicalCompactProfile (C.path t)) u=_
    rw [D,smul_add]

def sub (B C:PhysicalMovingProfilePath t):PhysicalMovingProfilePath t where
  path:=fun s=>B.path s-C.path s
  jet:=B.jet-C.jet
  parameter:=B.parameter.sub C.parameter
  radial:=fun u U=>(B.radial u U).sub (C.radial u U)
  rate:=by
    have T:=B.rate.sub C.rate
    rw [sub_zero] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin,Iio_mem_nhds (by norm_num: (0:ℝ)<1) |> mem_nhdsWithin_of_mem_nhds] with u up uh
    have D:=((B.radial u ⟨up,uh⟩).hasDerivAt.sub (C.radial u ⟨up,uh⟩).hasDerivAt).deriv
    symm
    change u • deriv (frozenPhysicalCompactProfile (B.path t)-frozenPhysicalCompactProfile (C.path t)) u=_
    rw [D,smul_sub]

def scalar (B:PhysicalMovingProfilePath t) (c:ℝ→ℝ) {c1:ℝ} (D:HasDerivAt c c1 t):
    PhysicalMovingProfilePath t where
  path:=fun s=>c s • B.path s
  jet:=c t • B.jet+c1 • B.path t
  parameter:=D.smul B.parameter
  radial:=fun u U=>(B.radial u U).const_smul (c t)
  rate:=by
    have T:=B.rate.const_smul (c t)
    rw [smul_zero] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin,Iio_mem_nhds (by norm_num: (0:ℝ)<1) |> mem_nhdsWithin_of_mem_nhds] with u up uh
    have V:=((B.radial u ⟨up,uh⟩).hasDerivAt.const_smul (c t)).deriv
    symm
    change u • deriv (c t • frozenPhysicalCompactProfile (B.path t)) u=_
    rw [V,smul_comm]

def constReal (c:ℝ→ℝ) {c1:ℝ} (D:HasDerivAt c c1 t):PhysicalMovingProfilePath t where
  path:=fun s=>c s • (1:C(PhysicalCompactInterval,ℂ))
  jet:=c1 • (1:C(PhysicalCompactInterval,ℂ))
  parameter:=by
    have T:=D.smul (hasDerivAt_const t (1:C(PhysicalCompactInterval,ℂ)))
    rw [smul_zero,zero_add] at T
    exact T
  radial:=by
    intro u hu
    change DifferentiableAt ℝ (fun _ :ℝ=>c t • (1:ℂ)) u
    exact differentiableAt_const _
  rate:=by
    have H:(fun u:ℝ=>u • deriv (frozenPhysicalCompactProfile ((c t) • (1:C(PhysicalCompactInterval,ℂ)))) u)=
        (fun _=>0):=by
      funext u
      change u • deriv (fun _ :ℝ=>c t • (1:ℂ)) u=_
      simp
    rw [H]
    exact tendsto_const_nhds

theorem sub_terminal (B C:PhysicalMovingProfilePath t) (s:ℝ):
    (B.sub C).terminal s=B.terminal s-C.terminal s:=rfl

theorem scalar_terminal (B:PhysicalMovingProfilePath t) (c:ℝ→ℝ) {c1:ℝ}
    (D:HasDerivAt c c1 t) (s:ℝ):
    (B.scalar c D).terminal s=c s • B.terminal s:=rfl

end PhysicalMovingProfilePath

#print axioms PhysicalMovingProfilePath.sub
#print axioms PhysicalMovingProfilePath.scalar
end AdS4CFT3.Scalar.Thermal.Homogeneous
