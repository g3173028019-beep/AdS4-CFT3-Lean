import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMatrixCore
/-! Separate exact shear, mixed, and Maxwell eigenbasis limits with explicit master inputs. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HomogeneousStatic

theorem hydro_YY_limit {ι:Type*} {l:Filter ι} {a:ℝ} {K:ι→ℝ} {P M:ι→ℂ}
    {g:ℂ} (c0nz:(c0 a:ℂ)≠0)
    (Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)))
    (Rm:Tendsto (fun i=>(rootM a (K i):ℂ)) l (𝓝 0))
    (Δ:Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)))
    (P0:Tendsto (fun i=>(K i:ℂ)*P i) l (𝓝 g))
    (KM:Tendsto (fun i=>(K i:ℂ)*M i) l (𝓝 0)):
    Tendsto (fun i=>(K i:ℂ)*YY a (K i) (P i) (M i)) l (𝓝 g):=by
  have T:=((Rp.mul P0).sub (Rm.mul KM)).div Δ c0nz
  have H:Tendsto (fun i=>((rootP a (K i):ℂ)*((K i:ℂ)*P i)-
      (rootM a (K i):ℂ)*((K i:ℂ)*M i))/(delta a (K i):ℂ)) l (𝓝 g):=by
    simpa only [zero_mul,sub_zero,mul_div_cancel_left₀ _ c0nz,Pi.div_def,Pi.mul_apply] using T
  apply H.congr'
  exact Eventually.of_forall (fun i=>by unfold YY;ring)


end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
