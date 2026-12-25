import AdS4CFT3.HydroElectricRNFiniteKPolarAnalytic
import AdS4CFT3.HydroElectricRNFiniteKAnalyticResponse
/-!
# True polar retarded Robin response and limiting absorption

The actual incoming boundary value and ordinary first slope
are continuous on Re s≥0 and holomorphic on Re s>0.
The physical source combines them with the exact frequency
dependent Robin term. Dividing by its proven nonzero value
identifies the actual retarded polar Green function on the
entire closed causal domain, including algebraically special
frequencies where the axial-to-polar map may lose rank.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Scalar.Thermal

def Family.valueCurve (F:Family) (s:ℂ):ℂ:=F.selected 1 s 1
def Family.slopeCurve (F:Family) (s:ℂ):ℂ:=
  -lightSlope F.a F.K F.c s (F.selected 1 s) 1
def Family.sourceCurve (F:Family) (s:ℂ):ℂ:=
  F.slopeCurve s+((F.c/F.K:ℝ)-s)*F.valueCurve s
def Family.greenCurve (F:Family) (s:ℂ):ℂ:= -F.valueCurve s/F.sourceCurve s

lemma Family.selected_radialC (F:Family) {s:ℂ} (S:s∈closedRight):
    Continuous (F.selected 1 s):=(F.selected_spec 1 S).continuous

lemma Family.selected_cap (F:Family) {s:ℂ} (S:s∈closedRight) {x:ℝ} (X:x∈Ioc (0:ℝ) 1):
    ‖F.selected 1 s x‖≤F.amplitudeCap 1:=
  (F.selected_bound 1 S ⟨X.1.le,X.2⟩).trans
    (mul_le_mul_of_nonneg_left (F.weight_le X.2) (by positivity))

lemma light_flux_boundary (a K c:ℝ) (s:ℂ) (Y:ℝ→ℂ):
    lightSlope a K c s Y 1=Jost.flux 0 1 (w a s) (loadP a K c) (p a) Y 1:=by
  simp [lightSlope,Jost.flux,Jost.trim,show (1:ℝ)∈Ioc 0 1 by norm_num]

theorem Family.value_hol (F:Family):DifferentiableOn ℂ F.valueCurve openRight:=
  F.selected_hol 1 (by norm_num)
theorem Family.value_closed (F:Family):ContinuousOn F.valueCurve closedRight:=
  F.selected_closed 1 (by norm_num)

theorem Family.slope_hol (F:Family):DifferentiableOn ℂ F.slopeCurve openRight:=by
  have f:=F.flux_hol (Y:=F.selected 1) (show (1:ℝ)∈Ioc 0 1 by norm_num)
    (fun s S=>F.selected_radialC (open_closed S))
    (fun t T=>F.selected_hol 1 ⟨T.1.le,T.2⟩)
    (fun s S t T=>F.selected_cap (open_closed S) T)
  have e:F.slopeCurve= -(fun s=>Jost.flux 0 1 (w F.a s) (loadP F.a F.K F.c) (p F.a) (F.selected 1 s) 1):=by
    funext s;unfold Family.slopeCurve;rw [light_flux_boundary];rfl
  rw [e];exact f.neg

theorem Family.slope_closed (F:Family):ContinuousOn F.slopeCurve closedRight:=by
  have f:=F.flux_closed (Y:=F.selected 1) (show (1:ℝ)∈Ioc 0 1 by norm_num)
    (fun s S=>F.selected_radialC S)
    (fun t T=>F.selected_closed 1 ⟨T.1.le,T.2⟩)
    (fun s S t T=>F.selected_cap S T)
  have e:F.slopeCurve= -(fun s=>Jost.flux 0 1 (w F.a s) (loadP F.a F.K F.c) (p F.a) (F.selected 1 s) 1):=by
    funext s;unfold Family.slopeCurve;rw [light_flux_boundary];rfl
  rw [e];exact f.neg

theorem Family.source_hol (F:Family):DifferentiableOn ℂ F.sourceCurve openRight:=by
  have D:DifferentiableOn ℂ (fun s:ℂ=>((F.c/F.K:ℝ):ℂ)-s) openRight:=by fun_prop
  exact F.slope_hol.add (D.mul F.value_hol)
theorem Family.source_closed (F:Family):ContinuousOn F.sourceCurve closedRight:=
  F.slope_closed.add ((continuousOn_const.sub continuousOn_id).mul F.value_closed)

theorem Family.actual_readouts (F:Family) {s:ℂ} (S:s∈closedRight):
    F.valueCurve s=incomingY F.ha F.hot F.K0 F.rt S 1 0 ∧
    F.slopeCurve s=incomingD F.ha F.hot F.K0 F.rt S 1 0:=by
  constructor
  · unfold Family.valueCurve incomingY reverseField
    simp [F.selected_eq 1 S]
  · unfold Family.slopeCurve incomingD reverseSlope filledSlope
    simp [F.selected_eq 1 S]

theorem Family.actual_source (F:Family) {s:ℂ} (S:s∈closedRight):
    F.sourceCurve s=incomingSource F.ha F.hot F.K0 F.rt S:=by
  unfold Family.sourceCurve incomingSource robin
  rw [(F.actual_readouts S).1,(F.actual_readouts S).2]

theorem Family.curve_nonzero (F:Family) {s:ℂ} (S:s∈closedRight):F.sourceCurve s≠0:=by
  rw [F.actual_source S];exact incoming_source_ne F.ha F.hot F.K0 F.rt S

theorem Family.actual_green (F:Family) {s:ℂ} (S:s∈closedRight):
    F.greenCurve s=response F.ha F.hot F.K0 F.rt S:=by
  unfold Family.greenCurve response unitY
  rw [(F.actual_readouts S).1,F.actual_source S]
  ring

theorem Family.true_green_holomorphic (F:Family):
    DifferentiableOn ℂ F.greenCurve openRight:=
  F.value_hol.neg.div F.source_hol (fun s S=>F.curve_nonzero (open_closed S))

theorem Family.true_green_closed (F:Family):
    ContinuousOn F.greenCurve closedRight:=
  F.value_closed.neg.div F.source_closed (fun s S=>F.curve_nonzero S)

theorem Family.actual_limiting_absorption (F:Family) (ω:ℝ):
    Tendsto (fun ε:ℝ=>F.greenCurve (realAxis ω+(ε:ℂ)))
      (𝓝[>](0:ℝ)) (𝓝 (response F.ha F.hot F.K0 F.rt (realAxis_mem ω))) :=by
  rw [←F.actual_green (realAxis_mem ω)]
  apply (F.true_green_closed (realAxis ω) (realAxis_mem ω)).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have q:=Complex.continuous_ofReal.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    simpa only [Complex.ofReal_zero,add_zero] using q.const_add (realAxis ω)
  · filter_upwards [self_mem_nhdsWithin] with ε (E:0<ε)
    show 0≤(realAxis ω+(ε:ℂ)).re
    simpa [realAxis,Complex.mul_re,Complex.add_re] using E.le

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
