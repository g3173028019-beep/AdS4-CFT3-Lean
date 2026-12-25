import AdS4CFT3.DiskBlackBraneSmallWindow

/-!
# A Banach fixed point imposing both disk boundary conditions

The log radius is integrated from the fixed boundary circle t=0,
whereas the weighted momentum is integrated from the regular axis t=1.
These are opposite endpoints of a single integral map. A fixed point
is constructed in a closed ball of continuous curves on the full
interval, not obtained by assuming two independently shot germs match.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskThermal.BlackBrane

abbrev DiskPath := AxisPath 1
abbrev DiskBall (b : ℝ) := ↥(closedBall (0:DiskPath) b)
def unitRay (t : ℝ) : Icc (0:ℝ) 1 := projIcc 0 1 zero_le_one t

theorem ray_path_bound {b : ℝ} (f : DiskBall b) (x : Icc (0:ℝ) 1) : ‖f.1 x‖≤b :=
  (f.1.norm_coe_le_norm x).trans (by simpa only [mem_closedBall,dist_zero_right] using f.2)

def windowAlong {b : ℝ} (m : ℝ) (f : DiskBall b) (t : ℝ) : ℝ×ℝ :=
  diskField m (unitRay t).1 (f.1 (unitRay t))

theorem windowAlong_cont {b m : ℝ} (W : FieldWindow m b) (f : DiskBall b) :
    Continuous (windowAlong m f) := by
  have c : Continuous unitRay := continuous_projIcc (h:=zero_le_one)
  let g : ℝ→Phase := fun t=>((unitRay t).1,f.1 (unitRay t))
  have cg : Continuous g := (continuous_subtypeVal.comp c).prodMk (f.1.continuous.comp c)
  have gmem (x : ℝ) : g x ∈ Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) b :=
    ⟨(unitRay x).2,by simpa only [mem_closedBall,dist_zero_right] using ray_path_bound f (unitRay x)⟩
  exact ContinuousOn.comp_continuous (f:=g) (g:=fun s:Phase=>diskField m s.1 s.2) W.continuous cg gmem

theorem windowAlong_bound {b m : ℝ} (W : FieldWindow m b) (f : DiskBall b) (t : ℝ) :
    ‖windowAlong m f t‖≤b := W.map_ball (unitRay t).2 (ray_path_bound f (unitRay t))

theorem windowAlong_dist {b m : ℝ} (W : FieldWindow m b) (f g : DiskBall b) (t : ℝ) :
    dist (windowAlong m f t) (windowAlong m g t)≤(1/2)*dist f g := by
  have H := W.lip _ (unitRay t).2 _ _ (ray_path_bound f (unitRay t)) (ray_path_bound g (unitRay t))
  exact H.trans (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (unitRay t)) (by norm_num))

def boundaryStep {b m : ℝ} (W : FieldWindow m b) (f : DiskBall b) : DiskBall b := by
  let F := windowAlong m f
  let G (y : ℝ) := (F (1-y)).2
  have C := windowAlong_cont W f
  have gC : Continuous G := C.snd.comp (continuous_const.sub continuous_id)
  let c : DiskPath := ⟨fun t=>(∫ x in (0:ℝ)..t.1,(F x).1,axisPrimitive G (1-t.1)),by
    apply Continuous.prodMk
    · exact (intervalIntegral.continuous_primitive (fun a b=>C.fst.intervalIntegrable a b) 0).comp continuous_subtypeVal
    · apply (axisPrimitive_cont gC zero_le_one le_rfl).comp_continuous
        (continuous_const.sub continuous_subtypeVal)
      intro x
      change 1-x.1∈Icc (0:ℝ) 1
      exact ⟨sub_nonneg.mpr x.2.2,by linarith [x.2.1]⟩⟩
  refine ⟨c,?_⟩
  rw [mem_closedBall,dist_zero_right]
  apply (c.norm_le W.positive.le).mpr
  intro t
  change max |∫ x in (0:ℝ)..t.1,(F x).1| |axisPrimitive G (1-t.1)| ≤ b
  apply max_le
  · have H := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun x=>(F x).1) (a:=0) (b:=t.1) (C:=b)
      (fun z _=>(norm_fst_le (F z)).trans (windowAlong_bound W f z))
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg t.2.1] at H
    exact H.trans (by simpa using mul_le_mul_of_nonneg_left t.2.2 W.positive.le)
  · have I : 1-t.1∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr t.2.2,by linarith [t.2.1]⟩
    have H := axisPrimitive_bound (f:=G) I (fun z _=>(norm_snd_le (F (1-z))).trans (windowAlong_bound W f (1-z)))
    exact H.trans (by simpa using mul_le_mul_of_nonneg_left I.2 W.positive.le)

theorem boundaryStep_contracts {b m : ℝ} (W : FieldWindow m b) :
    ContractingWith (1/2:ℝ≥0) (boundaryStep W) := by
  constructor
  · norm_num
  · apply LipschitzWith.of_dist_le_mul
    intro f g
    change dist (boundaryStep W f).1 (boundaryStep W g).1 ≤ _*dist f g
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    let F := windowAlong m f
    let G := windowAlong m g
    have cF := windowAlong_cont W f
    have cG := windowAlong_cont W g
    let B := (1/2:ℝ)*dist f g
    have b0 : 0≤B := mul_nonneg (by norm_num) dist_nonneg
    have D (x : ℝ) : max (dist (F x).1 (G x).1) (dist (F x).2 (G x).2) ≤ B := windowAlong_dist W f g x
    have I := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun z=>(F z).1-(G z).1) (a:=0) (b:=t.1)
      (C:=B) (fun z _=>(max_le_iff.mp (D z)).1)
    rw [intervalIntegral.integral_sub (cF.fst.intervalIntegrable _ _) (cG.fst.intervalIntegrable _ _),
      Real.norm_eq_abs,sub_zero,abs_of_nonneg t.2.1] at I
    have it : 1-t.1∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr t.2.2,by linarith [t.2.1]⟩
    have J := axisPrimitive_dist (cF.snd.comp (continuous_const.sub continuous_id))
      (cG.snd.comp (continuous_const.sub continuous_id)) it (fun z _=>(max_le_iff.mp (D (1-z))).2)
    change max |(∫ z in (0:ℝ)..t.1,(F z).1)-(∫ z in (0:ℝ)..t.1,(G z).1)|
      (dist (axisPrimitive (fun z=>(F (1-z)).2) (1-t.1)) (axisPrimitive (fun z=>(G (1-z)).2) (1-t.1))) ≤ B
    exact max_le (I.trans (by simpa using mul_le_mul_of_nonneg_left t.2.2 b0))
      (J.trans (by simpa using mul_le_mul_of_nonneg_left it.2 b0))

theorem boundary_fixed_path {m b : ℝ} (W : FieldWindow m b) :
    ∃ A F : ℝ→ℝ×ℝ, Continuous A ∧ Continuous F ∧ ∀ t∈Icc (0:ℝ) 1,
      ‖A t‖≤b ∧ F t=diskField m t (A t) ∧
      A t=(∫ x in (0:ℝ)..t,(F x).1,axisPrimitive (fun x=>(F (1-x)).2) (1-t)) := by
  letI : Nonempty (DiskBall b) := ⟨⟨0,mem_closedBall_self W.positive.le⟩⟩
  letI : CompleteSpace (DiskBall b) := isClosed_closedBall.completeSpace_coe
  let h := boundaryStep_contracts W
  let f := h.fixedPoint (boundaryStep W)
  have fix : boundaryStep W f=f := h.fixedPoint_isFixedPt
  let A (t : ℝ) := f.1 (unitRay t)
  let F := windowAlong m f
  refine ⟨A,F,f.1.continuous.comp (continuous_projIcc (h:=zero_le_one)),windowAlong_cont W f,?_⟩
  intro t ht
  have e : unitRay t=⟨t,ht⟩ := projIcc_of_mem zero_le_one ht
  refine ⟨ray_path_bound f _,?_,?_⟩
  · unfold F windowAlong A; rw [e]
  · have P := congrArg (fun f:DiskBall b=>f.1 ⟨t,ht⟩) fix.symm
    change f.1 (unitRay t)=_
    rw [e]
    exact P

#print axioms boundary_fixed_path
end AdS4CFT3.DiskThermal.BlackBrane
