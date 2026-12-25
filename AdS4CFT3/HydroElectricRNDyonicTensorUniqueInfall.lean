import AdS4CFT3.HydroElectricRNDyonicTensorTipCoercivity
import AdS4CFT3.HydroElectricRNDyonicTensorBoundaryLinearity
/-!
# Uniqueness of the regular causal tensor wave, including the real axis

A finite C¹ EF horizon excludes an extra solution with zero horizon
value. The proof integrates the completed-square differential inequality
on the open-to-closed radial interval; it does not assume an analytic
horizon power series or that every ingoing solution came from a Jost
construction. Lower-half retarded frequencies are deliberately not
included in this uniqueness assertion.
-/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open Polarizations

theorem tip_limit {h n b:ℝ} {Y:ℝ→ℂ} (I:ingoing h Y):
    Tendsto (tipEnergy h n b Y) (𝓝[>]h) (𝓝 (normSq (Y h))):=by
  obtain ⟨hc,D,_,jl⟩:=I
  have hl:=hc.tendsto.mono_left (nhdsWithin_mono h Ioi_subset_Ici_self)
  have qr:Tendsto (fun r:ℝ=>(q h n b r:ℂ)) (𝓝[>] h) (𝓝 (q h n b h:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((qD h n b h).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have dz:Tendsto (fun r:ℝ=>r-h) (𝓝[>] h) (𝓝 0):=by
    have L:Tendsto (fun r:ℝ=>r-h) (𝓝[>] h) (𝓝 (h-h)):=
      (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const h
    simpa only [sub_self] using L
  have A:= (continuous_normSq.continuousAt.tendsto.comp hl).add
    (dz.mul (continuous_normSq.continuousAt.tendsto.comp (qr.mul jl)))
  change Tendsto (fun r=>normSq (Y r)+(r-h)*normSq ((q h n b r:ℂ)*deriv Y r)) _ _
  simpa only [Function.comp_def,zero_mul,add_zero] using A

theorem zero_infall {h n b:ℝ} {z:ℂ} {Y:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (S:shell h n b z Y) (I:ingoing h Y) (zero:Y h=0):
    ∀r:ℝ,h<r→Y r=0 ∧ deriv Y r=0:=by
  intro R hR
  let M:=rateBound h n b R z
  let m:ℝ→ℝ:=fun r=>Real.exp (-M*(r-h))
  let V:ℝ→ℝ:=fun r=>m r*tipEnergy h n b Y r
  have md (r:ℝ):HasDerivAt m (-M*m r) r:=by
    apply ((((hasDerivAt_id' r).sub_const h).const_mul (-M)).exp).congr_deriv
    unfold m;ring
  have d (r:ℝ) (hr:h<r):HasDerivAt V
      (-M*m r*tipEnergy h n b Y r+m r*rate h n b r z Y) r:=
    (md r).fun_mul (tip_deriv hp hot hr S)
  have monotone:AntitoneOn V (Ioc h R):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc h R)
    · intro r hr;exact (d r hr.1).continuousAt.continuousWithinAt
    · intro r hr;exact (d r (interior_subset hr).1).differentiableAt.differentiableWithinAt
    · intro r hr;have a:=interior_subset hr
      rw [(d r a.1).deriv]
      have g:=mul_nonneg (Real.exp_pos (-M*(r-h))).le
        (sub_nonneg.mpr (growth (Y:=Y) hp hot a.1 a.2 causal))
      change 0≤m r*(M*tipEnergy h n b Y r-rate h n b r z Y) at g
      linarith only [g]
  have B:Tendsto V (𝓝[>]h) (𝓝 0):=by
    have L:=((md h).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi h))).mul
      (tip_limit (n:=n) (b:=b) I)
    simpa only [V,zero,Complex.normSq_zero,mul_zero] using L
  have N:V R≤0:=by
    apply ge_of_tendsto B
    filter_upwards [Ioo_mem_nhdsGT hR] with v hv using monotone ⟨hv.1,hv.2.le⟩ ⟨hR,le_rfl⟩ hv.2.le
  have U:tipEnergy h n b Y R≤0:=by
    by_contra! pos;exact (not_lt_of_ge N) (mul_pos (Real.exp_pos _) pos)
  have P:=Complex.normSq_nonneg (Y R)
  have Q:=mul_nonneg (sub_nonneg.mpr hR.le) (Complex.normSq_nonneg (weightSlope h n b Y R))
  unfold tipEnergy at U
  have y0:normSq (Y R)=0:=by linarith
  have w0:(R-h)*normSq (weightSlope h n b Y R)=0:=by linarith
  have wz:=Complex.normSq_eq_zero.mp ((mul_eq_zero.mp w0).resolve_left (sub_ne_zero.mpr hR.ne'))
  exact ⟨Complex.normSq_eq_zero.mp y0,(mul_eq_zero.mp wz).resolve_left
    (Complex.ofReal_ne_zero.mpr (q_positive hp hot hR.le).ne')⟩

theorem normalized_unique {h n b:ℝ} {z:ℂ} {H G:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (p:shell h n b z H) (g:shell h n b z G) (ph:ingoing h H) (gh:ingoing h G)
    (seed:H h=G h):∀r:ℝ,h<r→H r=G r ∧ deriv H r=deriv G r:=by
  let Y:=mix 1 (-1) H G
  have zero:Y h=0:=by simp [Y,mix,seed]
  have Q:=zero_infall hp hot causal (shell_mix p g) (regular_mix p g ph gh) zero
  intro r hr;obtain ⟨A,D⟩:=Q r hr
  rw [(first (a:=1) (b:= -1) (p r hr).1 (g r hr).1).deriv] at D
  exact ⟨sub_eq_zero.mp (by simpa [Y,mix,←sub_eq_add_neg] using A),
    sub_eq_zero.mp (by simpa [Y,mix,←sub_eq_add_neg] using D)⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
