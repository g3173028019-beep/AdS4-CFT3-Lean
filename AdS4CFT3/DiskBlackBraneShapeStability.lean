import AdS4CFT3.DiskBlackBraneLinearShape
import AdS4CFT3.DiskBlackBraneSmallExistence

/-!
# Stability and the physical derivative of the small-mass disk

The exact global Euler solution differs from its explicit linear tangent
by O(m²), uniformly from the boundary through the axis, for both height
and slope. This is a statement about all actual extremals in this window,
not just an expansion of the Lagrangian evaluated on a trial surface.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def diskPrimitive (F : ℝ→ℝ×ℝ) (t : ℝ) : ℝ×ℝ :=
  (∫ x in (0:ℝ)..t,(F x).1,axisPrimitive (fun x=>(F (1-x)).2) (1-t))

theorem diskPrimitive_nonexpansive {F G : ℝ→ℝ×ℝ} (cF : Continuous F) (cG : Continuous G)
    {a : ℝ} (ha : 0≤a) (H : ∀ x∈Icc (0:ℝ) 1, dist (F x) (G x)≤a)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : dist (diskPrimitive F t) (diskPrimitive G t)≤a := by
  have it : 1-t∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩
  have D (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      max (dist (F x).1 (G x).1) (dist (F x).2 (G x).2)≤a := H x hx
  have I := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun z=>(F z).1-(G z).1) (a:=0) (b:=t)
    (C:=a) (by
      intro z hz; rw [uIoc_of_le ht.1] at hz
      exact (max_le_iff.mp (D z ⟨hz.1.le,hz.2.trans ht.2⟩)).1)
  rw [intervalIntegral.integral_sub (cF.fst.intervalIntegrable _ _) (cG.fst.intervalIntegrable _ _),
    Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at I
  have J := axisPrimitive_dist (cF.snd.comp (continuous_const.sub continuous_id))
    (cG.snd.comp (continuous_const.sub continuous_id)) it (B:=a) (by
      intro z hz
      exact (max_le_iff.mp (D (1-z) ⟨by linarith [hz.2,it.2],by linarith [hz.1]⟩)).2)
  change max |(∫ z in (0:ℝ)..t,(F z).1)-(∫ z in (0:ℝ)..t,(G z).1)|
    (dist (axisPrimitive (fun z=>(F (1-z)).2) (1-t)) (axisPrimitive (fun z=>(G (1-z)).2) (1-t)))≤a
  exact max_le (I.trans (by simpa using mul_le_mul_of_nonneg_left ht.2 ha))
    (J.trans (by simpa using mul_le_mul_of_nonneg_left it.2 ha))

def tangentSource (m t : ℝ) : ℝ×ℝ := (m*diskLinearSlope t,m*(-12*t))

theorem tangent_primitive (m t : ℝ) : diskPrimitive (tangentSource m) t=tangentState m t :=
  Prod.ext (diskLinearHeight_integral m t) (diskLinearCharge_primitive m t)

theorem boundary_path_tangent_bound {m b C : ℝ} (W : FieldWindow m b) (mb : 3*m≤b) (c0 : 0≤C)
    {A F : ℝ→ℝ×ℝ} (cA : Continuous A) (cF : Continuous F)
    (H : ∀ t∈Icc (0:ℝ) 1, ‖A t‖≤b ∧ F t=diskField m t (A t) ∧ A t=diskPrimitive F t)
    (R : ∀ t∈Icc (0:ℝ) 1, dist (diskField m t (tangentState m t)) (tangentSource m t)≤C*m^2) :
    ∀ t∈Icc (0:ℝ) 1, dist (A t) (tangentState m t)≤2*C*m^2 ∧
      dist (F t) (tangentSource m t)≤2*C*m^2 := by
  have cT : Continuous (tangentState m) := by unfold tangentState diskLinearHeight diskLinearCharge; fun_prop
  have cS : Continuous (tangentSource m) := by unfold tangentSource diskLinearSlope; fun_prop
  let D (t : ℝ) := dist (A t) (tangentState m t)
  have cD : Continuous D := cA.dist cT
  obtain ⟨s,hs,MAX⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1)) cD.continuousOn
  let B := (1/2)*D s+C*m^2
  have D0 : 0≤D s := dist_nonneg
  have B0 : 0≤B := by unfold B; positivity
  have source (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : dist (F t) (tangentSource m t)≤B := by
    rw [(H t ht).2.1]
    apply (dist_triangle _ (diskField m t (tangentState m t)) _).trans
    have L := W.lip t ht (A t) (tangentState m t) (H t ht).1 ((tangentState_norm ht W.mass.1).trans mb)
    exact add_le_add (L.trans (mul_le_mul_of_nonneg_left (MAX ht) (by norm_num))) (R t ht)
  have ds : D s≤B := by
    change dist (A s) (tangentState m s)≤B
    rw [(H s hs).2.2,←tangent_primitive]
    exact diskPrimitive_nonexpansive cF cS B0 source hs
  intro t ht
  have smax : D t≤D s := MAX ht
  constructor
  · change D t≤_; unfold B at ds; linarith
  · apply (source t ht).trans; unfold B at *; linarith

/-- Uniform quadratic remainder on actual black-brane disks. -/
theorem small_disk_shape_error : ∃ ε>0, ∃ C≥0, ∀ m∈Icc (0:ℝ) ε, ∀ u p,
    Extremal m u p →
    (∀ t∈Icc (0:ℝ) 1, |u t-m*diskLinearHeight t|≤C*m^2) ∧
    (∀ t∈Ioc (0:ℝ) 1, |p t-m*diskLinearSlope t|≤C*m^2) := by
  obtain ⟨b,bp,ε,e,W⟩ := small_mass_window
  obtain ⟨C,C0,R⟩ := tangent_field_residual
  refine ⟨min ε (b/3),lt_min e (by positivity),2*C,by positivity,?_⟩
  intro m hm u p S
  have J := W m ⟨hm.1,hm.2.trans (min_le_left _ _)⟩
  have mb : 3*m≤b := by linarith [hm.2.trans (min_le_right ε (b/3))]
  obtain ⟨A,F,cA,cF,H⟩ := boundary_fixed_path J
  have Q := boundary_path_tangent_bound J mb C0 cA cF H (R m J.mass (mb.trans J.unitBound))
  obtain ⟨ue,pe⟩ := extremal_unique S (extremal_of_boundary_path J cA cF H) hm.1
  constructor
  · intro t ht; rw [ue ht]
    exact (le_max_left _ _).trans (Q t ht).1
  · intro t ht; rw [pe ht]
    have tc := Ioc_subset_Icc_self ht
    have V := diskField_velocity m t (A t)
    change |jetV (t,m,A t)-m*diskLinearSlope t|≤_
    rw [←V,←(H t tc).2.1]
    exact (le_max_left _ _).trans (Q t tc).2

#print axioms small_disk_shape_error
end AdS4CFT3.DiskThermal.BlackBrane
