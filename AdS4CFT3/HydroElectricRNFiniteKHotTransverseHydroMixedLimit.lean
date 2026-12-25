import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMatrixCore
/-! Separate exact shear, mixed, and Maxwell eigenbasis limits with explicit master inputs. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HomogeneousStatic

lemma hydro_YA_scale_identity (a K μ:ℝ) (K0:0≤K) (P M:ℂ):
    2*(μ:ℂ)/(delta a K:ℂ)*((K:ℂ)*P-(K:ℂ)*M)=
      (Real.sqrt K:ℂ)*YA a K (2*μ*Real.sqrt K) P M:=by
  let d:ℂ:=(delta a K:ℂ)
  let r:ℂ:=(Real.sqrt K:ℂ)
  have sq:r^2=(K:ℂ):=by unfold r;exact_mod_cast Real.sq_sqrt K0
  unfold YA
  push_cast
  change 2*(μ:ℂ)/d*((K:ℂ)*P-(K:ℂ)*M)=r*(2*(μ:ℂ)*r*(P-M)/d)
  rw [←sq]
  ring

theorem hydro_YA_limit {ι:Type*} {l:Filter ι} {a μ:ℝ} {K:ι→ℝ} {P M:ι→ℂ}
    {g:ℂ} (c0nz:(c0 a:ℂ)≠0) (KP:∀ᶠ i in l,0<K i)
    (Δ:Tendsto (fun i=>(delta a (K i):ℂ)) l (𝓝 (c0 a:ℂ)))
    (P0:Tendsto (fun i=>(K i:ℂ)*P i) l (𝓝 g))
    (KM:Tendsto (fun i=>(K i:ℂ)*M i) l (𝓝 0)):
    Tendsto (fun i=>(Real.sqrt (K i):ℂ)*YA a (K i) (2*μ*Real.sqrt (K i)) (P i) (M i)) l
      (𝓝 (2*(μ:ℂ)/(c0 a:ℂ)*g)):=by
  have C:Tendsto (fun i=>2*(μ:ℂ)/(delta a (K i):ℂ)) l (𝓝 (2*(μ:ℂ)/(c0 a:ℂ))):=
    (tendsto_const_nhds (x:=2*(μ:ℂ))).div Δ c0nz
  have H:Tendsto (fun i=>2*(μ:ℂ)/(delta a (K i):ℂ)*((K i:ℂ)*P i-(K i:ℂ)*M i)) l
      (𝓝 (2*(μ:ℂ)/(c0 a:ℂ)*g)):=by simpa only [sub_zero] using C.mul (P0.sub KM)
  apply H.congr'
  filter_upwards [KP] with i I
  exact hydro_YA_scale_identity a (K i) μ I.le (P i) (M i)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
