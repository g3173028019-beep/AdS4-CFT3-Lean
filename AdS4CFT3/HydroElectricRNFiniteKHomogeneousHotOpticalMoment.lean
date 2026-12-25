import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalGreen
/-!
# The actual normalized homogeneous optical radial moment

At every closed-causal frequency including zero, use the
same selected Volterra field in the physical inverse radius
and divide by its true nonzero UV source. The bounded
horizon-normalized incoming amplitudes give dominated
convergence of its full radial moment. Normalization
therefore preserves relative closed-domain continuity of
both the horizon trace and the actual integral.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open HomogeneousStatic AdS4CFT3.Scalar.Thermal

def hotUnitField (a:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ) (u:ℝ):ℂ:=
  selected a 0 0 ha hot 1 s (1-u)/sourceCurve a 0 0 ha hot s

def hotUnitSlope (a:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ) (u:ℝ):ℂ:=
  -filledSlope a 0 0 s 1 (selected a 0 0 ha hot 1 s) (1-u)/sourceCurve a 0 0 ha hot s

lemma hotUnit_actual {a:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ} (S:s∈closedRight):
    RegularEF a 0 0 s (hotUnitField a ha hot s) (hotUnitSlope a ha hot s)∧
    hotUnitField a ha hot s 0=1∧canonical s (hotUnitField a ha hot s) (hotUnitSlope a ha hot s)=opticalGreen a ha hot s:=by
  let Y:=incomingField (K:=0) (c:=0) ha hot S 1
  let D:=incomingSlope (K:=0) (c:=0) ha hot S 1
  obtain ⟨A,_,_⟩:=incoming_spec (K:=0) (c:=0) ha hot S 1
  let g:ℂ:=(sourceCurve a 0 0 ha hot s)⁻¹
  have Yeq:hotUnitField a ha hot s=fun u=>g*Y u:=by
    funext u
    unfold hotUnitField g Y incomingField reverseField
    rw [selected_eq ha hot 1 S]
    ring
  have Deq:hotUnitSlope a ha hot s=fun u=>g*D u:=by
    funext u
    unfold hotUnitSlope g D incomingSlope reverseSlope
    rw [selected_eq ha hot 1 S]
    ring
  have Y0:g*Y 0=1:=by
    unfold Y g
    rw [←(actual_readouts (K:=0) (c:=0) ha hot S).1]
    exact inv_mul_cancel₀ (optical_source_curve_ne ha hot S)
  refine ⟨?_,?_,?_⟩
  · rw [Yeq,Deq]
    exact A.scale g
  · rw [Yeq]
    exact Y0
  · rw [Yeq,Deq]
    unfold canonical opticalGreen greenCurve
    dsimp only
    rw [Y0,(actual_readouts (K:=0) (c:=0) ha hot S).2]
    unfold g
    ring

lemma hotUnit_field_closed {a:ℝ} (ha:0≤a) (hot:a<3) {u:ℝ} (U:u∈Icc 0 1):
    ContinuousOn (fun s=>hotUnitField a ha hot s u) closedRight:=by
  exact (selected_closed ha hot 1 (FiniteKStability.reverse_maps U)).div (source_closed ha hot)
    (fun s S=>optical_source_curve_ne ha hot S)

def hotRawRadialMoment (a:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  ∫u in (0:ℝ)..1,selected a 0 0 ha hot 1 s (1-u)
def hotUnitMoment (a:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  hotRawRadialMoment a ha hot s/sourceCurve a 0 0 ha hot s

lemma hotUnit_moment_eq (a:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):
    hotUnitMoment a ha hot s=∫u in (0:ℝ)..1,hotUnitField a ha hot s u:=by
  unfold hotUnitMoment hotRawRadialMoment hotUnitField
  rw [intervalIntegral.integral_div]

lemma hotRaw_radial_cap {a:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ} (S:s∈closedRight)
    {u:ℝ} (U:u∈Icc 0 1):
    ‖selected a 0 0 ha hot 1 s (1-u)‖≤amplitudeCap a 0 0 1:=by
  have X:=FiniteKStability.reverse_maps U
  rw [selected_eq ha hot 1 S]
  have Q:=slab_solution (K:=0) (c:=0) ha hot S 1
  exact (slab_cap ha hot S Q _ X).trans
    (mul_le_mul_of_nonneg_left (weight_le (K:=0) (c:=0) ha hot X.2) (by positivity))

theorem hotRaw_radial_moment_closed {a:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousOn (hotRawRadialMoment a ha hot) closedRight:=by
  intro z Z
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>amplitudeCap a 0 0 1)
  · filter_upwards [self_mem_nhdsWithin] with s S
    exact ((selected_radialC ha hot S).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s S
    apply ae_of_all
    intro u U
    rw [uIoc_of_le zero_le_one] at U
    exact hotRaw_radial_cap ha hot S ⟨U.1.le,U.2⟩
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro u U
    rw [uIoc_of_le zero_le_one] at U
    exact selected_closed ha hot 1 (FiniteKStability.reverse_maps ⟨U.1.le,U.2⟩) z Z

theorem hotUnit_moment_closed {a:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousOn (hotUnitMoment a ha hot) closedRight:=
  (hotRaw_radial_moment_closed ha hot).div (source_closed ha hot) (fun s S=>optical_source_curve_ne ha hot S)

lemma hotUnit_static_exact {a:ℝ} (ha:0≤a) (hot:a<3):
    EqOn (hotUnitField a ha hot 0) (HomogeneousStatic.optical a 1) (Icc 0 1):=by
  obtain ⟨A,src,_⟩:=hotUnit_actual ha hot (s:=0) (by simp [closedRight])
  exact (actual_static_master_closed_form ha hot A src).1

theorem hotUnit_static_moment {a:ℝ} (ha:0≤a) (hot:a<3):
    hotUnitField a ha hot 0 1=1-(gamma a:ℂ)∧hotUnitMoment a ha hot 0=1-(gamma a:ℂ)/2:=by
  have E:=hotUnit_static_exact ha hot
  constructor
  · rw [E (show (1:ℝ)∈Icc 0 1 by norm_num)]
    simp [HomogeneousStatic.optical]
  · rw [hotUnit_moment_eq]
    rw [intervalIntegral.integral_congr E]
    unfold HomogeneousStatic.optical
    simp only [one_mul]
    let P:=fun u:ℝ=>(u:ℂ)-(gamma a:ℂ)*(u:ℂ)^2/2
    have D:∀u:ℝ,HasDerivAt P (1-(gamma a:ℂ)*(u:ℂ)) u:=by
      intro u
      have X:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
      apply (X.fun_sub (((X.fun_pow 2).const_mul (gamma a:ℂ)).div_const 2)).congr_deriv
      ring
    have C:Continuous (fun u:ℝ=>1-(gamma a:ℂ)*(u:ℂ)):=
      continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>D u) (C.intervalIntegrable _ _)]
    simp [P]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
