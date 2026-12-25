import AdS4CFT3.MellinD6MixedCurvature
/-! # A global Ward residue just above the 2244 twist-four shell

At s=6, the seemingly removable u=−2 pole of the full s-channel Ward
identity has a residue involving the s=4 XX component at v=−1. A local
six-point-in-Mellin-slice value of M₆ is only required to be regular.
This removes one further direction of the on-shell difference equation. -/
namespace AdS4CFT3.MellinD6MixedEdge
open Filter Set MellinWard MellinR4Vertex MellinD6MixedWard MellinD6MixedCurvature
open scoped Topology
noncomputable section
structure Edge (M:Amp):Prop where
  ward:∀t:ℂ,t≠0→t≠ -2→ward₀ (lift M) 6 t 1=0
  reg:ContinuousAt (fun t:ℂ=>(M 6 (1+t)).yy) 0
def edge (M:Amp)(t:ℂ):ℂ:=
  -8*t*(t+2)^2*(M 6 (1+t)).yy-
  16*t*((t-2)*(on M (t/2)).xx+(t+1)*(on M (t/2)).xy)+16*(2-t)^2*(on M ((t-2)/2)).xx
theorem residue (M:Amp)(t:ℂ):t*edge M t=A₀ (lift M) 6 t 1 (4-6-t):=by
  simp only [edge,A₀,lift,times,on,den,n10,n20,n11,a00,a10,a20,a11]
  norm_num;ring_nf
theorem continuous_zero {f:ℂ→ℂ}{z:ℂ}(h:ContinuousAt f z)(puncture:∀ᶠ t in 𝓝[≠] z,f t=0):f z=0:=
  tendsto_nhds_unique (h.continuousWithinAt (s:={z}ᶜ)).tendsto (tendsto_const_nhds.congr' (puncture.mono fun _ ht=>ht.symm))
theorem endpoint {M:Amp}(D:Local M)(E:Edge M):(on M (-1)).xx=0:=by
  have cont:ContinuousAt (edge M) 0:=by
    unfold edge
    simp only [D.xx,D.xy]
    have cx:Continuous (fun t:ℂ=>D.PX.eval (t/2)):=D.PX.continuous.comp (continuous_id.div_const _)
    have cy:Continuous (fun t:ℂ=>D.PY.eval (t/2)):=D.PY.continuous.comp (continuous_id.div_const _)
    have cp:Continuous (fun t:ℂ=>D.PX.eval ((t-2)/2)):=D.PX.continuous.comp (by fun_prop)
    have u₀:=(show ContinuousAt (fun t:ℂ=> -8*t*(t+2)^2) 0 by fun_prop).mul E.reg
    have u₁:=((show ContinuousAt (fun t:ℂ=>t-2) 0 by fun_prop).mul cx.continuousAt).add
      ((show ContinuousAt (fun t:ℂ=>t+1) 0 by fun_prop).mul cy.continuousAt)
    have u₂:=(show ContinuousAt (fun t:ℂ=>16*t) 0 by fun_prop).mul u₁
    exact (u₀.sub u₂).add ((show ContinuousAt (fun t:ℂ=>16*(2-t)^2) 0 by fun_prop).mul cp.continuousAt)
  have z:∀ᶠ t in 𝓝[≠] (0:ℂ),edge M t=0:=by
    have h:∀ᶠ t in 𝓝[≠] (0:ℂ),t≠ -2:=((continuousAt_id (x:=(0:ℂ))).eventually_ne (show (0:ℂ)≠ -2 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,h] with t ht ht'
    have nz:t≠0:=ht
    have eq:=clear (lift M) 6 t 1 (4-6-t) rfl (by intro e;apply ht';linear_combination -e)
      (by intro e;apply nz;linear_combination -e)
    exact (mul_eq_zero.mp ((residue M t).trans (eq.1.symm.trans (by rw [E.ward t nz ht',mul_zero])))).resolve_left nz
  have h:=continuous_zero cont z;norm_num [edge] at h;exact h
/-- Full-shell reconstruction may include the two degenerate Mellin chart
points when the relevant tensor component is globally continuous, as it is
for any polynomial contact. -/
theorem extend_zero {f:ℂ→ℂ}(h:Continuous f)(hz:∀v:ℂ,Good v→f v=0)(v:ℂ):f v=0:=by
  by_cases e:v=0
  · subst v
    apply continuous_zero h.continuousAt
    have h':∀ᶠ t in 𝓝[≠] (0:ℂ),t≠1:=((continuousAt_id (x:=(0:ℂ))).eventually_ne zero_ne_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,h'] with t h0 h1;exact hz t ⟨h0,h1⟩
  by_cases e':v=1
  · subst v
    apply continuous_zero h.continuousAt
    have h':∀ᶠ t in 𝓝[≠] (1:ℂ),t≠0:=((continuousAt_id (x:=(1:ℂ))).eventually_ne one_ne_zero).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,h'] with t h1 h0;exact hz t ⟨h0,h1⟩
  exact hz v ⟨e,e'⟩
#print axioms endpoint
end
end AdS4CFT3.MellinD6MixedEdge
