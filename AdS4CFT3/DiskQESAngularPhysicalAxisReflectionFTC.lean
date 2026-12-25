import AdS4CFT3.DiskQESAngularFiniteModeRimFluxLimit

/-!
# Actual axis reflection and finite endpoint current limit
The physical disk axis t↑1 is the genuine rim s↓0 of
the reflected coordinate s=1−t. The actual one-sided
filter maps exchange these endpoints. Ordinary real FTC
for an integrable derivative yields a finite actual
axis current limit. This reusable bridge avoids assuming
that a classical interior current extends continuously
to the axis before its integrability is proved.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

theorem actual_reflect_axis_from_rim :
    Tendsto (fun t:ℝ=>1-t) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have T:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
    simpa only [sub_zero] using T.const_sub (1:ℝ)
  · filter_upwards [self_mem_nhdsWithin] with t T
    change 1-t<1
    linarith only [show 0<t from T]

theorem actual_reflect_rim_from_axis :
    Tendsto (fun t:ℝ=>1-t) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have T:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=nhdsWithin_le_nhds
    simpa only [sub_self] using T.const_sub (1:ℝ)
  · filter_upwards [self_mem_nhdsWithin] with t T
    exact sub_pos.mpr (show t<1 from T)

theorem actual_integrable_derivative_axis_limit {F G : ℝ→ℝ}
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt F (G t) t)
    (I : IntervalIntegrable G volume 0 1):
    ∃ℓ:ℝ,Tendsto F (𝓝[<] (1:ℝ)) (𝓝 ℓ) := by
  let f:=fun s=>F (1-s)
  let g:=fun s=> -G (1-s)
  have I0:IntervalIntegrable g volume 0 1:=by
    change IntervalIntegrable (-(fun s=>G (1-s))) volume 0 1
    simpa only [sub_self,sub_zero] using ((I.comp_sub_left 1).symm).neg
  have D0:∀t∈Ioo (0:ℝ) 1,HasDerivAt f (g t) t:=by
    intro t T
    have X:1-t∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr T.2,by linarith only [T.1]⟩
    have K:HasDerivAt (fun s:ℝ=>1-s) (-1) t:=by simpa using (hasDerivAt_id' t).const_sub 1
    apply ((D (1-t) X).comp t K).congr_deriv
    change G (1-t)*(-1)= -G (1-t)
    ring
  obtain ⟨ℓ,E⟩:=actual_integrable_current_rim_limit zero_lt_one D0 I0
  refine ⟨ℓ,?_⟩
  apply (E.comp actual_reflect_rim_from_axis).congr
  intro t
  change F (1-(1-t))=F t
  rw [sub_sub_cancel]

#print axioms actual_integrable_derivative_axis_limit
end AdS4CFT3.DiskQES.Angular
