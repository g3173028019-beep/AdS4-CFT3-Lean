import AdS4CFT3.HydroElectricRNDyonicTensorRadialEnergy
/-!
# Causal rigidity with the actual future horizon and AdS boundary

For Re(z)<0 the EF energy is nonincreasing. A horizon-regular wave
with vanishing UV strain and finite UV momentum starts at nonpositive
energy and ends at zero. Therefore its energy and its radial derivative
vanish at every exterior radius. No spectral assumption or lower bound
on the boundary source is needed. At Re(z)=0 one still obtains a
horizon-intensity restriction, but not the coercive bulk conclusion.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open CompactDC Flow

lemma dot_limit {ι:Type*} {l:Filter ι} {f g:ι→ℂ} {x y:ℂ}
    (F:Tendsto f l (𝓝 x)) (G:Tendsto g l (𝓝 y)):
    Tendsto (fun t=>dot (f t) (g t)) l (𝓝 (dot x y)):=
  ((Complex.continuous_re.continuousAt.tendsto.comp F).mul
    (Complex.continuous_re.continuousAt.tendsto.comp G)).add
   ((Complex.continuous_im.continuousAt.tendsto.comp F).mul
    (Complex.continuous_im.continuousAt.tendsto.comp G))

theorem horizon_flux {h n b:ℝ} (hp:0<h) (z:ℂ) {H:ℝ→ℂ} (I:ingoing h H):
    Tendsto (flux h n b z H) (𝓝[>] h) (𝓝 (-(h:ℂ)^2*z*H h)):=by
  obtain ⟨hc,D,_,jl⟩:=I
  have hl:=hc.tendsto.mono_left (nhdsWithin_mono h Ioi_subset_Ici_self)
  have bc:= (fixed_horizon hp n b).2.continuousAt
  have bl:Tendsto (fun r:ℝ=>(black h n b r:ℂ)) (𝓝[>] h) (𝓝 0):=by
    have Hc:=Complex.continuous_ofReal.continuousAt.tendsto.comp
      (bc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi h)))
    simpa only [Function.comp_def,(fixed_horizon hp n b).1,Complex.ofReal_zero] using Hc
  have rl:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>] h) (𝓝 (h:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have A:=(rl.pow 2).mul ((bl.mul jl).sub (hl.const_mul z))
  rw [show -(h:ℂ)^2*z*H h=(h:ℂ)^2*((0:ℂ)*D-z*H h) by ring]
  exact A

theorem horizon_energy {h n b:ℝ} (hp:0<h) (z:ℂ) {H:ℝ→ℂ} (I:ingoing h H):
    Tendsto (energy h n b z H) (𝓝[>] h) (𝓝 (-h^2*Complex.normSq (z*H h))):=by
  have hl:=I.1.tendsto.mono_left (nhdsWithin_mono h Ioi_subset_Ici_self)
  rw [←horizon_power];exact dot_limit (hl.const_mul _) (horizon_flux hp _ I)

theorem zero_energy {h n b:ℝ} {z F:ℂ} {H:ℝ→ℂ} (hp:0<h)
    (hot:0<temperature h n b) (causal:z.re≤0) (S:shell h n b z H) (I:ingoing h H)
    (uv:Tendsto H atTop (𝓝 0)) (res:Tendsto (flux h n b z H) atTop (𝓝 F)):
    ∀r:ℝ,h<r→energy h n b z H r=0:=by
  have upper:=antitone hp hot causal S
  have uvE:Tendsto (energy h n b z H) atTop (𝓝 0):=by
    change Tendsto (fun r=>dot (z*H r) (flux h n b z H r)) atTop (𝓝 0)
    have l:=dot_limit (uv.const_mul z) res
    rwa [mul_zero,show dot (0:ℂ) F=0 by simp [dot]] at l
  intro r hr
  have hi:energy h n b z H r≤ -h^2*Complex.normSq (z*H h):=by
    apply ge_of_tendsto (horizon_energy hp z I)
    filter_upwards [Ioo_mem_nhdsGT hr] with y hy using upper hy.1 hr hy.2.le
  have lo:0≤energy h n b z H r:=by
    apply le_of_tendsto uvE
    filter_upwards [eventually_ge_atTop r] with y hy using upper hr (hr.trans_le hy) hy
  exact le_antisymm (hi.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (Complex.normSq_nonneg _))) lo

theorem no_zero_source_wave {h n b:ℝ} {z F:ℂ} {H:ℝ→ℂ} (hp:0<h)
    (hot:0<temperature h n b) (causal:z.re<0) (S:shell h n b z H) (I:ingoing h H)
    (uv:Tendsto H atTop (𝓝 0)) (res:Tendsto (flux h n b z H) atTop (𝓝 F)):
    (∀r:ℝ,h<r→H r=0 ∧ deriv H r=0) ∧ F=0:=by
  have E:=zero_energy hp hot causal.le S I uv res
  have P:∀r:ℝ,h<r→deriv H r=0:=by
    intro r hr
    have c:HasDerivAt (energy h n b z H) 0 r:=by
      apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with y hy using E y hy
    have eq:=(energy_deriv hp hr S).unique c
    have no:z.re*r^2*black h n b r≠0:=
      mul_ne_zero (mul_ne_zero causal.ne (pow_ne_zero 2 (hp.trans hr).ne')) (lapse_positive hp hot hr).ne'
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left no)
  have V:∀r:ℝ,h<r→H r=0:=by
    intro r hr
    have same:∀ᶠx in (atTop:Filter ℝ),H x=H r:=by
      filter_upwards [eventually_gt_atTop h] with x hx
      exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun _ g=>(S _ g).1.differentiableWithinAt) P hx hr
    exact (tendsto_nhds_unique uv (tendsto_const_nhds.congr' (same.mono (fun _ e=>e.symm)))).symm
  refine ⟨fun r hr=>⟨V r hr,P r hr⟩,?_⟩
  apply tendsto_nhds_unique res
  apply tendsto_const_nhds.congr';filter_upwards [eventually_gt_atTop h] with r hr
  simp [flux,P r hr,V r hr]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
