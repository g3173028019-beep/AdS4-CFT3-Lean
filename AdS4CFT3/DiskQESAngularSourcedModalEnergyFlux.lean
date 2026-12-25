import AdS4CFT3.DiskQESAngularFiniteModeRimFluxLimit

/-!
# Literal on-shell modal energy flux identity
A strong physical shifted Jacobi current J=p v′−A
with J′=q²wv+qB has actual boundary energy flux
v J. Its derivative is precisely the real modal quadratic
energy density minus the physical radial source work plus
the physical angular source work. This compact identity
is independent of any endpoint assumptions, and extends to
the full physical chart when the actual boundary fluxes
are shown to vanish.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

def physicalModalEnergyFlux (v A : ℝ→ℝ) (t : ℝ) : ℝ :=
  v t*(radialWeight t*deriv v t-A t)

def physicalModalEnergyResidual (q : ℕ) (v A B : ℝ→ℝ) (t : ℝ) : ℝ :=
  radialWeight t*(deriv v t)^2+(q:ℝ)^2*angularWeight t*(v t)^2-A t*deriv v t+(q:ℝ)*B t*v t

theorem actual_modal_energy_flux_derivative (q : ℕ) {v A B : ℝ→ℝ} (V : radialC2 v)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv v x-A x)
      ((q:ℝ)^2*angularWeight t*v t+(q:ℝ)*B t) t)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (physicalModalEnergyFlux v A) (physicalModalEnergyResidual q v A B t) t := by
  unfold physicalModalEnergyFlux physicalModalEnergyResidual
  apply ((V t T).1.hasDerivAt.fun_mul (D t T)).congr_deriv
  ring

theorem actual_modal_energy_residual_integrable {q : ℕ} {v A B : ℝ→ℝ}
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (W : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume)
    (S : IntegrableOn (fun t=>A t*deriv v t) (Ioo (0:ℝ) 1) volume)
    (T : IntegrableOn (fun t=>(q:ℝ)*B t*v t) (Ioo (0:ℝ) 1) volume):
    IntervalIntegrable (physicalModalEnergyResidual q v A B) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ((R.add W).sub S |>.add T)

theorem actual_modal_energy_flux_exists_axis_limit (q : ℕ) {v A B : ℝ→ℝ} (V : radialC2 v)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv v x-A x)
      ((q:ℝ)^2*angularWeight t*v t+(q:ℝ)*B t) t)
    (I : IntervalIntegrable (physicalModalEnergyResidual q v A B) volume 0 1):
    ∃ℓ:ℝ,Tendsto (physicalModalEnergyFlux v A) (𝓝[<] (1:ℝ)) (𝓝 ℓ) := by
  let F:=physicalModalEnergyFlux v A
  let G:=physicalModalEnergyResidual q v A B
  let f:=fun s=>F (1-s)
  let g:=fun s=> -G (1-s)
  have I0:IntervalIntegrable g volume 0 1:=by
    change IntervalIntegrable (-(fun s=>G (1-s))) volume 0 1
    simpa only [sub_self,sub_zero] using ((I.comp_sub_left 1).symm).neg
  have D0:∀t∈Ioo (0:ℝ) 1,HasDerivAt f (g t) t:=by
    intro t T
    have X:1-t∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr T.2,by linarith only [T.1]⟩
    have K:HasDerivAt (fun s:ℝ=>1-s) (-1) t:=by simpa using (hasDerivAt_id' t).const_sub 1
    apply ((actual_modal_energy_flux_derivative q V D X).comp t K).congr_deriv
    change G (1-t)*(-1)= -G (1-t)
    ring
  obtain ⟨ℓ,E⟩:=actual_integrable_current_rim_limit zero_lt_one D0 I0
  have M:Tendsto (fun s:ℝ=>1-s) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have Z:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=nhdsWithin_le_nhds
      simpa only [sub_self] using Z.const_sub (1:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with t T
      exact sub_pos.mpr (show t<1 from T)
  refine ⟨ℓ,?_⟩
  apply (E.comp M).congr
  intro t
  change F (1-(1-t))=F t
  rw [sub_sub_cancel]

theorem actual_modal_full_energy_balance {q : ℕ} {v A B : ℝ→ℝ} (V : radialC2 v)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv v x-A x)
      ((q:ℝ)^2*angularWeight t*v t+(q:ℝ)*B t) t)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (W : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume)
    (S : IntegrableOn (fun t=>A t*deriv v t) (Ioo (0:ℝ) 1) volume)
    (T : IntegrableOn (fun t=>(q:ℝ)*B t*v t) (Ioo (0:ℝ) 1) volume)
    (L0 : Tendsto (physicalModalEnergyFlux v A) (𝓝[>] (0:ℝ)) (𝓝 0))
    (L1 : Tendsto (physicalModalEnergyFlux v A) (𝓝[<] (1:ℝ)) (𝓝 0)):
    (∫t in Ioo (0:ℝ) 1,radialWeight t*(deriv v t)^2+(q:ℝ)^2*angularWeight t*(v t)^2)=
      ∫t in Ioo (0:ℝ) 1,A t*deriv v t-(q:ℝ)*B t*v t := by
  have I:=actual_modal_energy_residual_integrable R W S T
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun t T=>actual_modal_energy_flux_derivative q V D T) I L0 L1
  rw [sub_self,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at E
  let r:=fun t=>radialWeight t*(deriv v t)^2
  let w:=fun t=>(q:ℝ)^2*angularWeight t*(v t)^2
  let a:=fun t=>A t*deriv v t
  let b:=fun t=>(q:ℝ)*B t*v t
  have RI:IntegrableOn r (Ioo (0:ℝ) 1) volume:=R
  have WI:IntegrableOn w (Ioo (0:ℝ) 1) volume:=W
  have AI:IntegrableOn a (Ioo (0:ℝ) 1) volume:=S
  have BI:IntegrableOn b (Ioo (0:ℝ) 1) volume:=T
  change (∫t in Ioo (0:ℝ) 1,(r+w-a) t+b t)=0 at E
  rw [integral_add ((RI.add WI).sub AI) BI] at E
  change (∫t in Ioo (0:ℝ) 1,(r+w) t-a t)+(∫t in Ioo (0:ℝ) 1,b t)=0 at E
  rw [integral_sub (RI.add WI) AI] at E
  change (∫t in Ioo (0:ℝ) 1,r t+w t)-(∫t in Ioo (0:ℝ) 1,a t)+(∫t in Ioo (0:ℝ) 1,b t)=0 at E

  rw [integral_sub S T]
  linarith only [E]

#print axioms actual_modal_energy_flux_exists_axis_limit
#print axioms actual_modal_full_energy_balance
end AdS4CFT3.DiskQES.Angular
