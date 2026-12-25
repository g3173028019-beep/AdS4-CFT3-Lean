import AdS4CFT3.HydroElectricRNFluidGravityTensor

/-!
# The regular, source-free stationary tensor coefficient is unique

The tensor ODE alone admits a second radial solution. Continuity of
the physical canonical flux at the horizon, not an arbitrary gauge or
a guessed constant of integration, removes that mode. The boundary
value at infinite radius then kills precisely the remaining constant.
-/
noncomputable section
set_option maxHeartbeats 430000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Tensor

theorem constant_halfline {f:ℝ→ℝ} {h:ℝ} (c:ContinuousOn f (Ici h))
    (d:∀r:ℝ,h<r→HasDerivAt f 0 r) {r:ℝ} (hr:h≤r) : f r=f h := by
  rcases lt_or_eq_of_le hr with p|p
  · obtain ⟨z,hz,E⟩:=exists_deriv_eq_slope f p (c.mono Icc_subset_Ici_self) (fun z hz=>(d z hz.1).differentiableAt.differentiableWithinAt)
    rw [(d z hz.1).deriv] at E
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp E.symm).resolve_right (sub_ne_zero.mpr p.ne'))
  · rw [p]

theorem boundary_vanishes {a h:ℝ} (hot:a<3) :
    Tendsto (areal a h) atTop (𝓝 0) := by
  have z:Tendsto (fun r:ℝ=>h/r) atTop (𝓝 0) := by simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul h
  have d:= (profile_derivative hot (show (0:ℝ)∈Icc (0:ℝ) 1 by simp)).continuousAt.tendsto.comp z
  have e:=d.div_const h
  simp only [boundary,zero_div] at e;exact e

def trialFlux (a h:ℝ) (F:ℝ→ℝ) (r:ℝ) := r^4*black a (h/r)*deriv F r

theorem flux_uniqueness {a h:ℝ} (hp:0<h) {F:ℝ→ℝ}
    (regular:ContinuousOn (trialFlux a h F) (Ici h)) (eq:∀r:ℝ,h<r→HasDerivAt (trialFlux a h F) (-2*r) r)
    {r:ℝ} (hr:h≤r) : trialFlux a h F r=h^2-r^2 := by
  let g:=fun x:ℝ=>trialFlux a h F x+x^2
  have c:ContinuousOn g (Ici h) := regular.add ((continuous_id.pow 2).continuousOn)
  have d (x:ℝ) (p:h<x):HasDerivAt g 0 x := by
    apply ((eq x p).fun_add ((hasDerivAt_id' x).fun_pow 2)).congr_deriv;ring
  have z:trialFlux a h F h=0 := by simp [trialFlux,div_self hp.ne',black]
  have E:=constant_halfline c d hr;change trialFlux a h F r+r^2=trialFlux a h F h+h^2 at E
  rw [z,zero_add] at E;linarith

theorem physical_tensor_unique {a h:ℝ} (hot:a<3) (hp:0<h) {F:ℝ→ℝ}
    (c:ContinuousOn F (Ici h)) (diff:∀r:ℝ,h<r→DifferentiableAt ℝ F r)
    (regular:ContinuousOn (trialFlux a h F) (Ici h)) (eq:∀r:ℝ,h<r→HasDerivAt (trialFlux a h F) (-2*r) r)
    (noSource:Tendsto F atTop (𝓝 0)) : EqOn F (areal a h) (Ici h) := by
  let g:=fun x:ℝ=>F x-areal a h x
  have gc:ContinuousOn g (Ici h) := c.sub (fun r hr=>(areal_derivative hot hp hr).continuousAt.continuousWithinAt)
  have d (r:ℝ) (hr:h<r):HasDerivAt g 0 r := by
    have rp:=hp.trans hr;have u:h/r∈Ico (0:ℝ) 1 := ⟨(div_pos hp rp).le,(div_lt_one rp).mpr hr⟩
    have nz:r^4*black a (h/r)≠0 := mul_ne_zero (pow_ne_zero 4 rp.ne') (black_positive' hot u)
    have X:= (flux_uniqueness hp regular eq hr.le).trans (radial_flux hot hp hr.le).symm
    have e:deriv F r=deriv (areal a h) r := mul_left_cancel₀ nz X
    apply ((diff r hr).hasDerivAt.fun_sub (areal_derivative hot hp hr.le).differentiableAt.hasDerivAt).congr_deriv
    rw [e,sub_self]
  have all (x:ℝ) (hx:h≤x):g x=g h := constant_halfline gc d hx
  have hi:Tendsto g atTop (𝓝 (g h)) := tendsto_const_nhds.congr' ((eventually_ge_atTop h).mono fun x hx=>(all x hx).symm)
  have zero:Tendsto g atTop (𝓝 0) := by simpa only [g,sub_self] using noSource.sub (boundary_vanishes (h:=h) hot)
  have z:=tendsto_nhds_unique hi zero
  intro r hr;exact sub_eq_zero.mp ((all r hr).trans z)
where
  black_positive' {a u:ℝ} (hot:a<3) (p:u∈Ico (0:ℝ) 1) : black a u≠0 := by
    rw [factor];exact mul_ne_zero (sub_pos.mpr p.2).ne' (regularizer_positive hot ⟨p.1,p.2.le⟩).ne'

end AdS4CFT3.Planar.Hydro.FluidGravity.Tensor
