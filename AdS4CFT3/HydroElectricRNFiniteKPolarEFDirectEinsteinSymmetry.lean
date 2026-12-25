import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinParity
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinReflect
/-!
# Symmetry and parity of the direct EF Einstein tensor

The metric readout is polar: all perturbations odd under
y→−y vanish. This holds at the level of the directly contracted
covariant residual. The reflected entries of the symmetric
rank-two Einstein tensor agree, so the seven nonzero candidates
suffice to close every coordinate component.
-/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
open EFCovariant

theorem efEinstein_all_zero (b:Background) (s k:ℂ) (e d dd:EFComponents)
    (a0:b.a≠0) (x0:b.x≠0)
    (VV:efEinsteinResidual b s k e d dd 0 0=0)
    (VU:efEinsteinResidual b s k e d dd 0 1=0)
    (VZ:efEinsteinResidual b s k e d dd 0 2=0)
    (UU:efEinsteinResidual b s k e d dd 1 1=0)
    (UZ:efEinsteinResidual b s k e d dd 1 2=0)
    (ZZ:efEinsteinResidual b s k e d dd 2 2=0)
    (YY:efEinsteinResidual b s k e d dd 3 3=0):
    ∀i j:Fin 4,efEinsteinResidual b s k e d dd i j=0:=by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=efEinstein_cross_y b s k e d dd
  obtain ⟨r₁,r₂,r₃⟩:=efEinstein_reflect_nonzero b s k e d dd a0 x0
  have v₁:=r₁.trans VU
  have v₂:=r₂.trans VZ
  have v₃:=r₃.trans UZ
  intro i j
  fin_cases i <;> fin_cases j
  · exact VV
  · exact VU
  · exact VZ
  · exact h₁
  · exact v₁
  · exact UU
  · exact UZ
  · exact h₂
  · exact v₂
  · exact v₃
  · exact ZZ
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact YY

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
