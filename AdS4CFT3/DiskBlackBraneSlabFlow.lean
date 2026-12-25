import AdS4CFT3.DiskBlackBraneClippedShooting

/-!
# True horizon-to-slab flow, without active clipping

Every tip load q in [0,1] gives an actual trajectory extending from
the axis all the way to any prescribed positive t=a. A solution of
the clipped map stays in the physical rectangle. K cannot go below
zero, K≤q, and j=t²Y stays between zero and one. At j=1 the undamped
source vanishes exactly and the geometric damping points inward.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def shotTilt (A : ℝ→ℝ×ℝ) (x : ℝ) := (1-x)^2*(A x).2
def rawShot (A : ℝ→ℝ×ℝ) (x : ℝ) := squareField (1-x,(A x).1,shotTilt A x)

structure SlabShot (a q : ℝ) (A : ℝ→ℝ×ℝ) : Prop where
  floorPositive : 0<a
  floorLeOne : a≤1
  tipLoad : q∈Icc (0:ℝ) 1
  continuous : Continuous A
  tip : A 0=(q,0)
  square : ∀ x∈Icc (0:ℝ) (1-a), 0≤(A x).1 ∧ (A x).1≤q ∧ shotTilt A x∈Icc (0:ℝ) 1
  flow : ∀ x∈Icc (0:ℝ) (1-a), A x=capPrimitive q (fun s=>clipShoot floorLeOne (s,A s)) x

theorem SlabShot.original {a q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) {x : ℝ} (hx : x∈Icc (0:ℝ) (1-a)) :
    clipShoot S.floorLeOne (x,A x)=rawShot A x := by
  have d := S.square x hx
  unfold clipShoot clipPhase rawShot shotTilt
  simp only [slabRay_fixed _ hx,clip_fixed ⟨d.1,d.2.1.trans S.tipLoad.2⟩]
  change squareField (1-x,(A x).1,unitClip (shotTilt A x))=squareField (1-x,(A x).1,shotTilt A x)
  rw [clip_fixed d.2.2]

theorem shotTilt_deriv {a q : ℝ} {A G : ℝ→ℝ×ℝ} (a0 : 0<a) (cG : Continuous G)
    (H : ∀ x∈Icc (0:ℝ) (1-a), A x=capPrimitive q G x) {x : ℝ} (hx : x∈Ioo (0:ℝ) (1-a)) :
    HasDerivAt (shotTilt A) ((1-x)^2*(G x).2-2*(1-x)*(A x).2/axisWeight x) x := by
  have it : x∈Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have w := weight_pos ⟨it.1,it.2.le⟩
  have dw : HasDerivAt axisWeight (2*(1-x)) x := by
    apply ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 2)).congr_deriv; ring
  have DP := axisPrimitive_weighted_deriv cG.snd it
  have D := (((hasDerivAt_id' x).const_sub 1).fun_pow 2).fun_mul (DP.fun_div dw w.ne')
  have ax : (A x).2=axisPrimitive (fun z=>(G z).2) x := congrArg Prod.snd (H x (Ioo_subset_Icc_self hx))
  apply D.congr_of_eventuallyEq ?_ |>.congr_deriv
  · rw [←ax]
    field_simp [w.ne']
    unfold axisWeight; ring
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have wy := weight_pos ⟨hy.1,by linarith [hy.2]⟩
    have ay : (A y).2=axisPrimitive (fun z=>(G z).2) y := congrArg Prod.snd (H y (Ioo_subset_Icc_self hy))
    change (1-y)^2*(A y).2=(1-y)^2*(axisWeight y*axisPrimitive (fun z=>(G z).2) y/axisWeight y)
    rw [←ay]; field_simp [wy.ne']

theorem exists_slab_shot {a q : ℝ} (a0 : 0<a) (a1 : a≤1) (hq : q∈Icc (0:ℝ) 1) :
    ∃ A : ℝ→ℝ×ℝ, SlabShot a q A := by
  obtain ⟨K,L⟩ := clipShoot_regular a0 a1
  obtain ⟨A,cA,H⟩ := long_axis_solution (sub_nonneg.mpr a1) (by linarith : 1-a≤1) L q
  let G (x : ℝ) := clipShoot a1 (x,A x)
  have cG : Continuous G := Continuous.comp (f:=fun x:ℝ=>(x,A x)) L.continuous (continuous_id.prodMk cA)
  have A0 : A 0=(q,0) := by simpa [capPrimitive] using H 0 ⟨le_rfl,sub_nonneg.mpr a1⟩
  have sign (x : ℝ) : (G x).1≤0 ∧ 0≤(G x).2 :=
    inward_field_sign ⟨a0.trans_le (slabRay_mem a1 x).1,(slabRay_mem a1 x).2⟩ (clip_mem _) (clip_mem _)
  have DK (x : ℝ) (hx : x∈Ioo (0:ℝ) (1-a)) : HasDerivAt (fun s=>(A s).1) (G x).1 x := by
    have D := intervalIntegral.integral_hasDerivAt_right (cG.fst.intervalIntegrable 0 x)
      cG.fst.aestronglyMeasurable.stronglyMeasurableAtFilter cG.fst.continuousAt
    apply (D.const_add q).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact congrArg Prod.fst (H y (Ioo_subset_Icc_self hy))
  have Kpos := ray_lower_barrier cA.fst.continuousOn (show 0≤(A 0).1 by rw [A0]; exact hq.1)
    (fun x hx=>(DK x hx).differentiableAt) (by
      intro x hx low
      rw [(DK x hx).deriv]
      change 0 ≤ inwardLoad _ (unitClip (A x).1) _
      rw [clip_low low.le,(inward_vacuum _ _).1])
  have chargePos (x : ℝ) (hx : x∈Icc (0:ℝ) (1-a)) : 0≤(A x).2 := by
    have Y : (A x).2=axisPrimitive (fun z=>(G z).2) x := congrArg Prod.snd (H x hx)
    rw [Y]; unfold axisPrimitive
    have x1 : x≤1 := by linarith [hx.2]
    apply div_nonneg (intervalIntegral.integral_nonneg hx.1 _) (weight_nonneg ⟨hx.1,x1⟩)
    intro z hz; exact mul_nonneg (weight_nonneg ⟨hz.1,hz.2.trans x1⟩) (sign z).2
  have DJ (x : ℝ) (hx : x∈Ioo (0:ℝ) (1-a)) := shotTilt_deriv a0 cG H hx
  have CJ : Continuous (shotTilt A) := by unfold shotTilt; fun_prop
  have J1 := ray_lower_barrier (continuous_const.sub CJ).continuousOn
    (show 0≤1-shotTilt A 0 by simp [shotTilt,A0])
    (fun x hx=>((DJ x hx).const_sub 1).differentiableAt) (by
      intro x hx low
      change 0≤deriv (fun y=>1-shotTilt A y) x
      rw [((DJ x hx).const_sub 1).deriv]
      have high : 1≤shotTilt A x := by change 1-shotTilt A x<0 at low; linarith
      have G0 : (G x).2=0 := by
        change inwardCharge (slabRay a1 x) (unitClip (A x).1) (unitClip ((slabRay a1 x)^2*(A x).2))=0
        rw [slabRay_fixed a1 (Ioo_subset_Icc_self hx)]
        change inwardCharge (1-x) (unitClip (A x).1) (unitClip (shotTilt A x))=0
        rw [clip_high high]
        exact (square_fold _ (by linarith [hx.2] : 0<1-x)).2.2.2
      rw [G0,mul_zero,zero_sub,neg_neg]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hx.2])) (chargePos x (Ioo_subset_Icc_self hx)))
        (weight_nonneg ⟨hx.1.le,by linarith [hx.2]⟩))
  refine ⟨A,a0,a1,hq,cA,A0,?_,H⟩
  intro x hx
  have k := congrArg Prod.fst (H x hx)
  change (A x).1=q+(∫s in (0:ℝ)..x,(G s).1) at k
  have neg := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun s=>(G s).1) (g:=fun _:ℝ=>(0:ℝ)) hx.1 (cG.fst.intervalIntegrable _ _)
    intervalIntegrable_const (fun s _=>(sign s).1)
  simp only [intervalIntegral.integral_zero] at neg
  have jj := J1 x hx
  change 0≤1-shotTilt A x at jj
  exact ⟨Kpos x hx,by linarith,⟨mul_nonneg (sq_nonneg _) (chargePos x hx),by linarith⟩⟩

#print axioms exists_slab_shot
end AdS4CFT3.DiskThermal.BlackBrane
