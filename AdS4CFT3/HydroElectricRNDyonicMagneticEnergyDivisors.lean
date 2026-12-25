import AdS4CFT3.HydroElectricRNDyonicCollisionMinor
import AdS4CFT3.HydroElectricRNDyonicFiniteMomentumAdmittance
/-!
# Eliminating the electromagnetic boundary source on the RN collision chart

Only source-independent contact/normalization changes are allowed. In
particular the Ward contact in the induced longitudinal current is retained.
The physical Schur projection onto zero electromagnetic sources can be
written without any of the individual meromorphic Green functions, even at
a simultaneous zero of their common denominator.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
namespace Collision
open PolarDuality.FiniteK

/-- z=α Eₓ, Jₓ=β π_t+γ h and measured energy θ π^t_t+δ h.
For standard EJL units α=−iνq; the Maxwell constraint fixes β and γ
up to overall current normalization. These factors can depend analytically
on frequency/momentum in the subsequent local theorem. -/
structure Units where
  α : ℂ
  β : ℂ
  γ : ℂ
  θ : ℂ
  δ : ℂ

def calibrated (N:Readout) (d:ℂ) (u:Units):Readout where
  energyMetric:=u.θ*N.energyMetric+u.δ*d
  energyElectric:=u.θ*u.α*N.energyElectric
  densityMetric:=u.β*N.densityMetric+u.γ*d
  densityElectric:=u.β*u.α*N.densityElectric

def reduced (N:Readout) (H:ℂ) (u:Units):ℂ :=
  u.α*(u.β*u.θ*H+u.β*u.δ*N.densityElectric-u.θ*u.γ*N.energyElectric)

theorem measured_minor (N:Readout) (d H:ℂ) (u:Units)
    (m:N.energyMetric*N.densityElectric-N.energyElectric*N.densityMetric=d*H):
    let P:=calibrated N d u
    P.energyMetric*P.densityElectric-P.energyElectric*P.densityMetric=d*reduced N H u:=by
  dsimp [calibrated,reduced];linear_combination (norm:=ring) u.θ*u.α*u.β*m

/-- Common nonzero factor c² can be removed for magnetic slope b=s²/c².
The un-divided c²,s² formulation below includes a purely magnetic brane. -/
def rotated (N:Readout) (H d U c s:ℂ):ℂ × ℂ :=
  (c^2*N.energyMetric+s^2*U*H,c^2*d+s^2*U*N.densityElectric)

theorem source_projection {N:Readout} {H d U c s:ℂ}
    (m:N.energyMetric*N.densityElectric-N.energyElectric*N.densityMetric=d*H)
    (dn:d≠0) (bd:(rotated N H d U c s).2≠0):
    let L:=N.densityElectric/d
    let W:=N.energyElectric/d
    let V:=N.densityMetric/d
    let S:=N.energyMetric/d
    den L U c s≠0 ∧
    S-s^2*W*U*V/den L U c s=(rotated N H d U c s).1/(rotated N H d U c s).2:=by
  dsimp only
  have split: den (N.densityElectric/d) U c s=(rotated N H d U c s).2/d:=by
    unfold den rotated;dsimp only;field_simp [dn] <;> ring
  rw [split];refine ⟨div_ne_zero bd dn,?_⟩
  let b:=(rotated N H d U c s).2
  have b0:b≠0:=bd
  let n:=(rotated N H d U c s).1
  have f:N.energyMetric*b-s^2*N.energyElectric*U*N.densityMetric=d*n:=by
    dsimp [b,n,rotated];linear_combination (norm:=ring) s^2*U*m
  change N.energyMetric/d-s^2*(N.energyElectric/d)*U*(N.densityMetric/d)/(b/d)=n/b
  field_simp [dn,b0] <;> linear_combination (norm:=ring) f

/-- The two entries vanish at the actual origin conditions *for every*
duality orientation and finite transverse admittance. This does not on
its own imply that their quotient is indeterminate: they might share a
local factor. Local independence is proved separately by a perturbation
of the nonsingular physical source/expectation Jacobian. -/
theorem central_fixed {x:Traces} (c0:x.eta=0) (a0:x.A=0) (d0:x.D=0)
    (a K ν C U c s:ℂ) (u:Units):
    let N:=num x a K ν C
    let NN:=calibrated N (src x) u
    rotated NN (reduced N (minor x a K) u) (src x) U c s=0:=by
  obtain ⟨D,S,W,V,L,H⟩:=centre c0 a0 d0 a K ν C
  dsimp only;apply Prod.ext <;> dsimp [rotated,calibrated,reduced] <;>
    simp [D,S,W,V,L,H]

theorem physical_schur {x:Traces} {a K ν C U c s:ℂ} (u:Units)
    (hk:K≠0) (hn:ν≠0) (sd:src x≠0):
    let N:=num x a K ν C
    let F:=calibrated N (src x) u
    let R:=rotated F (reduced N (minor x a K) u) (src x) U c s
    R.2≠0 → F.energyMetric/src x-
      s^2*(F.energyElectric/src x)*U*(F.densityMetric/src x)/
      den (F.densityElectric/src x) U c s=R.1/R.2:=by
  dsimp only;intro dr
  exact (source_projection (measured_minor _ _ _ _ (common_factor hk hn x a C)) sd dr).2

end Collision
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
