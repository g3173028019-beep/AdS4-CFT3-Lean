import AdS4CFT3.ThermalHairPolarDynamicActualBlocks
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Positivity of the actual compact-hyperbolic geometric chart

The background Einstein enthalpy identity
(r² Z/2 − r s)'=d, with positive lapse and a regular nonextremal
horizon, forces the enthalpy itself strictly positive everywhere.
Thus L=rZ−2s+λd>0 for λ>0 and T=L+2γr²p²s>0 for γ,s>0.
These chart conditions are derived from the original background,
rather than being separate spectral assumptions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

def enthalpyR (s Z:ℝ→ℝ) (r:ℝ):ℝ:=r^2*Z r/2-r*s r

theorem actual_enthalpy_real_jet {R:ℝ} {d s Z p b:ℝ→ℝ}
    (G:Background R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b)) {r:ℝ} (hr:R<r):
    HasDerivAt (enthalpyR s Z) (d r) r:=by
  have J:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.enthalpy r hr)
  have J':HasDerivAt (fun t:ℝ=>(((t^2*Z t/2-t*s t:ℝ):ℂ)).re) (d r) r:=by
    push_cast
    simpa only [realLift,Complex.reCLM_apply,Complex.ofReal_re,Function.comp_def] using J
  change HasDerivAt (fun t:ℝ=>t^2*Z t/2-t*s t) (d r) r
  simpa only [Complex.ofReal_re] using J'

theorem horizon_enthalpy_limit {R:ℝ} {s Z:ℝ→ℝ} {k:ℝ}
    (sz:Tendsto (realLift s) (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto (realLift Z) (𝓝[>]R) (𝓝 (k:ℂ))):
    Tendsto (enthalpyR s Z) (𝓝[>]R) (𝓝 (R^2*k/2)):=by
  have s0:Tendsto s (𝓝[>]R) (𝓝 0):=by
    simpa [Function.comp_def,realLift] using (Complex.continuous_re.tendsto (0:ℂ)).comp sz
  have Z0:Tendsto Z (𝓝[>]R) (𝓝 k):=by
    simpa [Function.comp_def,realLift] using (Complex.continuous_re.tendsto (k:ℂ)).comp Zz
  have r0:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  exact (show Tendsto (fun x:ℝ=>x^2*Z x/2-x*s x) (𝓝[>]R) (𝓝 (R^2*k/2)) by
    simpa using (((r0.pow 2).mul Z0).div_const 2).sub (r0.mul s0))

theorem actual_positive_exterior_ell {R:ℝ} {d s Z p b:ℝ→ℝ} {k lam:ℝ}
    (G:Background R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (dp:∀r>R,0<d r) (kp:0<k) (lp:0<lam)
    (sz:Tendsto (realLift s) (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto (realLift Z) (𝓝[>]R) (𝓝 (k:ℂ))):
    ∀r>R,0<ellR r (d r) (s r) (Z r) lam:=by
  let E:=enthalpyR s Z
  have h0:0<R^2*k/2:=by have rp:=G.radius;positivity
  have H:=horizon_enthalpy_limit sz Zz
  have J (r:ℝ) (hr:R<r):HasDerivAt E (d r) r:=actual_enthalpy_real_jet G hr
  have mono:MonotoneOn E (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
      (fun r h=>(J r h).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Ioi] at h;exact (J r h).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Ioi] at h;rw [(J r h).deriv];exact (dp r h).le
  intro r hr
  have e:R^2*k/2≤E r:=by
    apply le_of_tendsto H
    filter_upwards [Ioo_mem_nhdsGT hr] with t h
    exact mono h.1 hr h.2.le
  have Ep:0<E r:=h0.trans_le e
  have rp:=G.radius.trans hr
  have equivalence:ellR r (d r) (s r) (Z r) lam=2*E r/r+lam*d r:=by
    dsimp [ellR,E,enthalpyR];field_simp [rp.ne'] <;> ring
  rw [equivalence]
  exact add_pos (div_pos (mul_pos (by norm_num) Ep) rp) (mul_pos lp (dp r hr))

theorem chart_total_nonzero_from_ell {r d s Z p γ lam:ℝ}
    (ep:0<ellR r d s Z lam) (gp:0<γ) (sp:0<s):
    total r d s Z p γ lam≠0:=by
  have h:total r d s Z p γ lam=((ellR r d s Z lam+2*γ*r^2*p^2*s:ℝ):ℂ):=by
    dsimp [total,ell,ellR];push_cast;rfl
  rw [h]
  apply Complex.ofReal_ne_zero.mpr
  exact (add_pos_of_pos_of_nonneg ep (by positivity)).ne'

theorem reconstruct_positive_physical_jets {R:ℝ} {d s Z p b M:ℝ→ℝ} {k γ lam:ℝ}
    (G:Background R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ)
    (dp:∀r>R,0<d r) (sp:∀r>R,0<s r) (kp:0<k) (lp:0<lam) (gp:0<γ)
    (sz:Tendsto (realLift s) (𝓝[>]R) (𝓝 0)) (Zz:Tendsto (realLift Z) (𝓝[>]R) (𝓝 (k:ℂ))):
    PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ:=by
  have E:=actual_positive_exterior_ell G dp kp lp sz Zz
  exact ⟨G,B.speed,B.gradient,fun r h=>chart_total_nonzero_from_ell (E r h) gp (sp r h)⟩

#print axioms actual_positive_exterior_ell
#print axioms reconstruct_positive_physical_jets
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
