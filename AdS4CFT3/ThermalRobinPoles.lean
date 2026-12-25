import AdS4CFT3.ThermalRobinGrowth
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Analytic.Uniqueness

/-! Growing roots of the physical Robin determinant are actual poles of
the retarded mixed response, not values at which Lean's total reciprocal
happens to equal zero. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate
noncomputable section

lemma nonconstant_den {s:ℝ}(S:0<s)(U:s<1)(κ xi:ℝ){ω:ℂ}(W:0<ω.im):
    ¬((fun z:ℂ=>(κ:ℂ)-green s xi z) =ᶠ[𝓝 ω] 0):=by
  let V:Set ℂ:={z|0<z.im};let f:=fun z:ℂ=>(κ:ℂ)-green s xi z
  have H:AnalyticOnNhd ℂ f V:=fun _ hz=>analyticAt_const.sub (green_UHP S xi hz)
  intro E;have Z:=H.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_halfSpace_im_gt 0).isPreconnected W E
  obtain ⟨γ,P,Q⟩:=((eventually_gt_atTop (0:ℝ)).and ((euclid_top S U xi).eventually_lt_atBot κ)).exists
  have K:=Z (show imaginaryMode γ∈V from by change 0<(imaginaryMode γ).im;rwa[imaginary_im])
  change (κ:ℂ)-green s xi (imaginaryMode γ)=0 at K;rw[euclid_product,sub_eq_zero,Complex.ofReal_inj] at K;exact Q.ne K.symm

/-- Finite strictly negative meromorphic order at every unstable Robin
root, for the actual incoming boundary coefficient. -/
theorem growing_pole {s κ xi:ℝ}{ω:ℂ}(S:0<s)(U:s<1)(W:0<ω.im)(K:robinDen s κ xi ω=0):
    meromorphicOrderAt (mixedThermalGreen s κ xi) ω<0:=by
  let f:=fun z:ℂ=>(κ:ℂ)-green s xi z
  have A:AnalyticAt ℂ f ω:=analyticAt_const.sub (green_UHP S xi W)
  have F:f ω=0:=sub_eq_zero.mpr ((robinDen_zero_iff S U W).mp K).symm
  have N:∀ᶠ z in 𝓝[≠] ω, f z≠0:=A.eventually_eq_zero_or_eventually_ne_zero.resolve_left (nonconstant_den S U κ xi W)
  have T:Tendsto f (𝓝[≠] ω) (𝓝[≠] 0):=tendsto_nhdsWithin_iff.mpr ⟨by simpa only[F] using A.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={ω}ᶜ)),N⟩
  have M:MeromorphicAt (mixedThermalGreen s κ xi) ω:=A.meromorphicAt.inv
  exact (tendsto_cobounded_iff_meromorphicOrderAt_neg M).mp (tendsto_inv₀_nhdsNE_zero.comp T)

theorem sharp_thermal_robin {s κ:ℝ}(S:0<s)(U:s<1):
    (∃xi:ℝ,∃ω:ℂ,0<ω.im ∧ meromorphicOrderAt (mixedThermalGreen s κ xi) ω<0) ↔ κ<criticalRobin s:=by
  constructor
  · rintro ⟨xi,ω,W,P⟩;by_contra! H;exact (not_lt_of_ge (mixedGreen_holomorphic S U H xi W).meromorphicOrderAt_nonneg) P
  · intro H;obtain ⟨g,G,E⟩:=(unique_edge_growth S U H).exists
    exact ⟨0,imaginaryMode g,(imaginary_im g).symm ▸ G,growing_pole S U ((imaginary_im g).symm ▸ G) E⟩

theorem bulk_growing_band {s κ:ℝ}(S:0<s)(U:s<1)(H:κ<criticalRobin s):
    ∃δ:ℝ,0<δ ∧ ∀xi:ℝ,|xi|<δ→∃γ:ℝ,0<γ ∧ robinDen s κ xi (imaginaryMode γ)=0 ∧
      meromorphicOrderAt (mixedThermalGreen s κ xi) (imaginaryMode γ)<0 ∧
      (∀u∈Ioo (0:ℝ) 1,compactKG (imaginaryMode γ) (thermalMass s) (angularSpec xi) (thermalField s xi (imaginaryMode γ)) u=0):=by
  obtain ⟨δ,D,A⟩:=unstable_band S U H;refine ⟨δ,D,?_⟩;intro xi X;obtain ⟨γ,P,K⟩:=A xi X
  have W:0<(imaginaryMode γ).im:=by rwa[imaginary_im]
  exact ⟨γ,P,K,growing_pole S U W K,fun _ hu=>thermal_compact_solution S U W hu⟩

#print axioms sharp_thermal_robin
#print axioms bulk_growing_band
end
end AdS4CFT3.Scalar.Thermal
