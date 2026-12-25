import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMatrixCore
/-! Separate exact shear, mixed, and Maxwell eigenbasis limits with explicit master inputs. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HomogeneousStatic

set_option maxHeartbeats 220000 in
theorem hydro_AA_limit {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a)
    {K:ι→ℝ} {P M:ι→ℂ} {ell:ℂ} (d0:ell+(shearD a:ℂ)≠0)
    (KP:∀ᶠ i in l,0<K i)
    (Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)))
    (Δ:Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)))
    (P0:Tendsto (fun i=>(K i:ℂ)*P i) l (𝓝 (1/(ell+(shearD a:ℂ)))))
    (M0:Tendsto M l (𝓝 (-(gamma a:ℂ)))):
    Tendsto (fun i=>AA a (K i) (P i) (M i)) l
      (𝓝 (-(gamma a:ℂ)*ell/(ell+(shearD a:ℂ)))):=by
  let p:=fun i=>(rootP a (K i):ℂ)
  let d:=fun i=>(delta a (K i):ℂ)
  let cK:=fun i=>(K i:ℂ)
  have cn:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have A:Tendsto (fun i=>p i/d i*M i) l (𝓝 ((c0 a:ℂ)/(c0 a:ℂ)*(-(gamma a:ℂ)))) :=
    (Rp.div Δ cn).mul M0
  have pd:Tendsto (fun i=>p i*d i) l (𝓝 ((c0 a:ℂ)*(c0 a:ℂ))):=Rp.mul Δ
  have pd0:(c0 a:ℂ)*(c0 a:ℂ)≠0:=mul_ne_zero cn cn
  have q:Tendsto (fun i=>4*(a:ℂ)/(p i*d i)) l (𝓝 (4*(a:ℂ)/((c0 a:ℂ)*(c0 a:ℂ)))):=
    (tendsto_const_nhds (x:=4*(a:ℂ))).div pd pd0
  have B:Tendsto (fun i=>4*(a:ℂ)/(p i*d i)*(cK i*P i)) l
      (𝓝 (4*(a:ℂ)/((c0 a:ℂ)*(c0 a:ℂ))*(1/(ell+(shearD a:ℂ))))):=q.mul P0
  have T: Tendsto (fun i=>p i/d i*M i+4*(a:ℂ)/(p i*d i)*(cK i*P i)) l
      (𝓝 ((c0 a:ℂ)/(c0 a:ℂ)*(-(gamma a:ℂ))+
        4*(a:ℂ)/((c0 a:ℂ)*(c0 a:ℂ))*(1/(ell+(shearD a:ℂ))))):=
    A.add B
  rw [optical_hydrodynamic_interpolation ha d0] at T
  have E:(fun i=>p i/d i*M i+4*(a:ℂ)/(p i*d i)*(cK i*P i)) =ᶠ[l]
      (fun i=>AA a (K i) (P i) (M i)):=by
    filter_upwards [KP] with i I
    exact (physical_AA_scaled_decomposition ha I (P i) (M i)).symm
  exact T.congr' E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
