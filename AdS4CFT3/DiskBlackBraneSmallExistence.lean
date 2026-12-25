import AdS4CFT3.DiskBlackBraneBoundaryMap
import AdS4CFT3.DiskBlackBraneUniqueness

/-!
# Existence and uniqueness of complete thermal RT disks near vacuum

For all sufficiently small nonnegative masses the two-boundary Volterra
fixed point is an anchored, smooth-cap, everywhere exterior extremal of
the exact unexpanded black-brane area. The previous uniqueness theorem
now gives existence *and* uniqueness in this regime, not merely uniqueness
conditional on a global branch. The radius of the window is existential.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

set_option maxHeartbeats 550000 in
theorem extremal_of_boundary_path {m b : ℝ} (W : FieldWindow m b)
    {A F : ℝ→ℝ×ℝ} (cA : Continuous A) (cF : Continuous F)
    (H : ∀ t∈Icc (0:ℝ) 1, ‖A t‖≤b ∧ F t=diskField m t (A t) ∧
      A t=(∫ x in (0:ℝ)..t,(F x).1,axisPrimitive (fun x=>(F (1-x)).2) (1-t))) :
    Extremal m (fun t=>(A t).1) (fun t=>axisVelocity t (load m t (A t).1) ((A t).2/8)) := by
  let u (t : ℝ) := (A t).1
  let Y (t : ℝ) := (A t).2/8
  let K (t : ℝ) := load m t (u t)
  let p (t : ℝ) := axisVelocity t (K t) (Y t)
  let G (t : ℝ) := (F (1-t)).2
  have cu : Continuous u := cA.fst
  have cy : Continuous Y := cA.snd.div_const _
  have ck : Continuous K := by unfold K load; fun_prop
  have cg : Continuous G := cF.snd.comp (continuous_const.sub continuous_id)
  have Gm (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0≤K t ∧ K t≤1/2 ∧
      1/2≤taper t (K t) ∧ 0<axisGap t (K t) (Y t) := by
    have mem : (t,m,A t)∈vacuumTube := ⟨ht,W.mass,by simpa only [mem_closedBall,dist_zero_right] using
      ((H t ht).1.trans W.unitBound)⟩
    exact tube_geometry (s:=(t,m,A t)) mem
  have ex {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : K t<1 := by linarith [(Gm t ht).2.1]
  have cp : ContinuousOn p (Icc 0 1) := by
    have cT : Continuous (fun t=>taper t (K t)) := by unfold taper ang; fun_prop
    have cG : Continuous (fun t=>axisGap t (K t) (Y t)) := by unfold axisGap taper ang; fun_prop
    have cn : ContinuousOn (fun t=>axisNorm t (K t) (Y t)) (Icc 0 1) :=
      continuous_sqrt.comp_continuousOn (continuousOn_const.div cG.continuousOn (fun t h=>(Gm t h).2.2.2.ne'))
    exact (((((continuousOn_const.sub ck.continuousOn).mul (continuousOn_id.pow 2)).mul cy.continuousOn).mul cn).sub
      (continuousOn_id.mul ck.continuousOn)).div cT.continuousOn
      (fun t h=>(by linarith [(Gm t h).2.2.1] : 0<taper t (K t)).ne')
  have u0 : u 0=0 := by
    have f := congrArg Prod.fst (H 0 (show (0:ℝ)∈Icc 0 1 by norm_num)).2.2
    simpa [u] using f
  refine ⟨u0,cu.continuousOn,cp.mono Ioc_subset_Icc_self,?_,fun t h=>ex (Ioc_subset_Icc_self h),?_⟩
  · intro t ht
    have d := intervalIntegral.integral_hasDerivAt_right (cF.fst.intervalIntegrable 0 t)
      cF.fst.aestronglyMeasurable.stronglyMeasurableAtFilter cF.fst.continuousAt
    have v : (F t).1=p t := by
      rw [(H t (Ioo_subset_Icc_self ht)).2.1]
      exact diskField_velocity m t (A t)
    change HasDerivAt u (p t) t
    rw [←v]
    apply d.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact congrArg Prod.fst (H x (Ioo_subset_Icc_self hx)).2.2
  · intro t ht
    have h1 : 1-t∈Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,by linarith [ht.1]⟩
    have d := ((axisPrimitive_weighted_deriv cg h1).comp t ((hasDerivAt_id' t).const_sub 1)).div_const 8
    apply d.congr_of_eventuallyEq ?_ |>.congr_deriv
    · have f2 : (F t).2= -8*axisSource t (K t) (Y t) := by
        rw [(H t (Ioo_subset_Icc_self ht)).2.1]
        exact diskField_divergence ht.1.ne' (A t)
      change axisWeight (1-t)*G (1-t)* -(1:ℝ)/8=force t (K t) (axisVelocity t (K t) (Y t))
      dsimp only [G]
      rw [sub_sub_cancel,f2,weight_ray,sub_sub_cancel,axis_force_chart ht (ex (Ioo_subset_Icc_self ht))
        (Gm t (Ioo_subset_Icc_self ht)).2.2.2]
      ring
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      have J := congrArg Prod.snd (H x (Ioo_subset_Icc_self hx)).2.2
      change (A x).2=axisPrimitive G (1-x) at J
      change momentum x (K x) (axisVelocity x (K x) (Y x)) = axisWeight (1-x)*axisPrimitive G (1-x)/8
      rw [axis_momentum_chart hx (ex (Ioo_subset_Icc_self hx)) (Gm x (Ioo_subset_Icc_self hx)).2.2.2,
        weight_ray,sub_sub_cancel,←J]
      unfold Y; ring

theorem window_extremal {m b : ℝ} (W : FieldWindow m b) :
    ∃ u p : ℝ→ℝ, Extremal m u p := by
  obtain ⟨A,F,cA,cF,H⟩ := boundary_fixed_path W
  exact ⟨_,_,extremal_of_boundary_path W cA cF H⟩

theorem small_disk_exists :
    ∃ ε>0, ∀ m∈Icc (0:ℝ) ε, ∃ u p : ℝ→ℝ, Extremal m u p := by
  obtain ⟨_,_,ε,ep,W⟩ := small_mass_window
  exact ⟨ε,ep,fun m hm=>window_extremal (W m hm)⟩

theorem small_disk_exists_unique :
    ∃ ε>0, ∀ m∈Icc (0:ℝ) ε, ∃ u p : ℝ→ℝ, Extremal m u p ∧
      ∀ v q, Extremal m v q → EqOn u v (Icc 0 1) ∧ EqOn p q (Ioc 0 1) := by
  obtain ⟨ε,e,H⟩ := small_disk_exists
  refine ⟨ε,e,?_⟩
  intro m hm
  obtain ⟨u,p,S⟩ := H m hm
  exact ⟨u,p,S,fun _ _ T=>extremal_unique S T hm.1⟩

#print axioms small_disk_exists
#print axioms small_disk_exists_unique
end AdS4CFT3.DiskThermal.BlackBrane
