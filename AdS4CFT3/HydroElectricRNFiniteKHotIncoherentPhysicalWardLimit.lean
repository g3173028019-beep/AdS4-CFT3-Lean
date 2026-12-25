import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentPhysicalWard
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentPhysicalPath
/-!
# Actual projected Maxwell admittance and its Ward-compatible diffusive limit
The true longitudinal physical current/electric ratio of the
specified mixed metric-electric experiment is −sP₋.
For s/K→ell on the causal hydrodynamic scale it converges
to η ell/(ell+D_inc), including the special positive real
ratio. The purely static source has zero longitudinal current
while retaining nonzero density susceptibility.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar HotAxial HotShearHydro

theorem actual_hot_incoherent_mixed_admittance_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {μ:ℝ} (μ0:0<μ) (hot:μ^2<3) {q:ι→ℝ} (q0:∀i,q i≠0) (QL:Tendsto q l (𝓝 0))
    {s:ι→ℂ} (S:∀i,s i∈closedRight) (SL:Tendsto s l (𝓝 0))
    {ell:ℂ} (C:ell∈closedRight)
    (R:Tendsto (fun i=>s i/(((μ*q i)^2:ℝ):ℂ)) l (𝓝 ell))
    {h₀:ℂ} (h0:h₀≠0):
    let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
    Tendsto (fun i=>incoherentCurrentUV (F i) (S i) h₀/incoherentElectricUV (F i) h₀) l
      (𝓝 (opticalIncoherentResidue (μ^2)*ell/(ell+(incoherentD (μ^2):ℂ)))):=by
  let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
  let K:=fun i=>(F i).K
  let P:=fun i=>polarMinus (F i).apos.le (F i).hot (F i).Kpos (S i)
  have RL:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell):=R
  have T:Tendsto (fun i=>(K i:ℂ)*P i) l
    (𝓝 (limitingIncoherentPolar (μ^2) ell)):=
    incoherent_actual_path_polar_limit μ0 hot q0 QL S SL C R
  have U:=(RL.mul T).neg
  have E:-(ell*(-(opticalIncoherentResidue (μ^2))/(ell+(incoherentD (μ^2):ℂ))))=
     opticalIncoherentResidue (μ^2)*ell/(ell+(incoherentD (μ^2):ℂ)):=by ring
  unfold limitingIncoherentPolar at U
  rw [E] at U
  apply U.congr'
  exact Eventually.of_forall (fun i=>by
    change -(s i/(K i:ℂ)*((K i:ℂ)*P i))=
      incoherentCurrentUV (F i) (S i) h₀/incoherentElectricUV (F i) h₀
    rw [actual_hot_incoherent_mixed_admittance (F i) (S i) h0]
    have k:(K i:ℂ)≠0:=ofReal_ne_zero.mpr (F i).Kpos.ne'
    field_simp [k] <;>ring)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
