import AdS4CFT3.DiskBlackBraneAxisFixedPoint

/-!
# Local weighted ODE at a regular exterior cap

A C¹ field near (0,U,0) is extended from its Lipschitz neighborhood
only to construct a Volterra fixed point. Continuity keeps the initial
germ in that neighborhood; its differential equations use the original,
unmodified field. The arbitrary extension has no physical status.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem local_weighted_ode {F : Phase→ℝ×ℝ} {U : ℝ} (smooth : ContDiffAt ℝ 1 F (0,U,0)) :
    ∃ A : ℝ→ℝ×ℝ, Continuous A ∧ A 0=(U,0) ∧ ∃ e>0, e≤1 ∧ ∀ x∈Ioo (0:ℝ) e,
      HasDerivAt (fun y=>(A y).1) (F (x,A x)).1 x ∧
      HasDerivAt (fun y=>axisWeight y*(A y).2) (axisWeight x*(F (x,A x)).2) x := by
  obtain ⟨K,N,hN,hLip⟩ := smooth.exists_lipschitzOnWith
  obtain ⟨G,hG,hEq⟩ := hLip.extend_finite_dimension
  obtain ⟨d,d0,d1,A,cA,A0,fix⟩ := axis_fixed_path hG U
  have st : Continuous (fun x:ℝ=>(x,A x)) := continuous_id.prodMk cA
  have V : ∀ᶠ x in 𝓝 (0:ℝ), (x,A x)∈N := st.continuousAt.tendsto (by simpa only [A0] using hN)
  obtain ⟨r,r0,R⟩ := Metric.eventually_nhds_iff.mp V
  let e := min d r
  have e0 : 0<e := lt_min d0 r0
  have ed : e≤d := min_le_left _ _
  have er : e≤r := min_le_right _ _
  let P (x : ℝ) := G (x,A x)
  have cP : Continuous P := hG.continuous.comp st
  have I {x : ℝ} (h : x∈Ioo (0:ℝ) e) : x∈Icc (0:ℝ) d := ⟨h.1.le,h.2.le.trans ed⟩
  have inside {x : ℝ} (h : x∈Ioo (0:ℝ) e) : (x,A x)∈N := R (by
    rw [Real.dist_eq,sub_zero,abs_of_pos h.1]; exact h.2.trans_le er)
  refine ⟨A,cA,A0,e,e0,ed.trans d1,?_⟩
  intro x hx
  have EQ := hEq (inside hx)
  rw [EQ]
  constructor
  · have D := intervalIntegral.integral_hasDerivAt_right (cP.fst.intervalIntegrable 0 x)
      cP.fst.aestronglyMeasurable.stronglyMeasurableAtFilter cP.fst.continuousAt
    apply (D.const_add U).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact congrArg Prod.fst (fix y (I hy))
  · have D := axisPrimitive_weighted_deriv cP.snd (show x∈Ioo (0:ℝ) 1 from ⟨hx.1,hx.2.trans_le (ed.trans d1)⟩)
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact congrArg ((axisWeight y)*·) (congrArg Prod.snd (fix y (I hy)))

/-- Shrink the germ to an explicit interval on which both exteriority
and invertibility of the desingularized Legendre map hold. -/
theorem local_axis_evolution {m U : ℝ} (h : load m 1 U<1) :
    ∃ A : ℝ→ℝ×ℝ, Continuous A ∧ A 0=(U,0) ∧ ∃ e>0, e≤1/2 ∧
      (∀ x∈Icc (0:ℝ) e, load m (1-x) (A x).1<1 ∧
        0<axisGap (1-x) (load m (1-x) (A x).1) (A x).2) ∧
      ∀ x∈Ioo (0:ℝ) e,
        HasDerivAt (fun y=>(A y).1) (axisField m (x,A x)).1 x ∧
        HasDerivAt (fun y=>axisWeight y*(A y).2) (axisWeight x*(axisField m (x,A x)).2) x := by
  obtain ⟨A,CA,A0,d,d0,_,D⟩ := local_weighted_ode (axisField_regular h)
  let K (x : ℝ) := load m (1-x) (A x).1
  have kC : Continuous K := by unfold K load; fun_prop
  have gC : Continuous (fun x=>axisGap (1-x) (K x) (A x).2) := by unfold axisGap taper ang; fun_prop
  have k0 : K 0=load m 1 U := by simp [K,A0]
  have g0 : axisGap (1-0) (K 0) (A 0).2=1 := by simp [A0,axisGap,taper,ang]
  have E := (kC.continuousAt.eventually_lt continuousAt_const (k0 ▸ h)).and
    (continuousAt_const.eventually_lt gC.continuousAt (by rw [g0]; norm_num : 0<axisGap (1-0) (K 0) (A 0).2))
  obtain ⟨r,r0,R⟩ := Metric.eventually_nhds_iff.mp E
  let e := min (min d (1/2)) (r/2)
  have e0 : 0<e := lt_min (lt_min d0 (by norm_num)) (by linarith)
  have ed : e≤d := (min_le_left _ _).trans (min_le_left _ _)
  have eh : e≤1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have er : e≤r/2 := min_le_right _ _
  refine ⟨A,CA,A0,e,e0,eh,?_,fun x hx=>D x ⟨hx.1,hx.2.trans_le ed⟩⟩
  intro x hx
  apply R
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
  linarith [hx.2]

#print axioms local_axis_evolution
end AdS4CFT3.DiskThermal.BlackBrane
