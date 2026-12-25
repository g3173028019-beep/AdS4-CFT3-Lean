import AdS4CFT3.BulkBallDistancePushforward
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Full three-dimensional bulk ball-modular tomography, without homogeneity

Put X=(x,y,z) in the closed upper half-space and lift it to
(x,y,w=x²+y²+z²). The squared distance to every boundary center is
an affine projection of this lifted measure. All centers and radii
determine those projections, hence every characteristic-function
frequency with nonzero w coefficient. Continuity gives the missing
plane; injectivity of characteristic functions and the continuous
inverse lift recover the original spatial measure. The argument
does not replace tensor gravity equations by scalar tomography.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace
namespace AdS4CFT3.BulkBallTomography

abbrev HalfSpace := ℝ×ℝ×ℝ≥0
abbrev Lifted := EuclideanSpace ℝ (Fin 3)
def tuple (a b c : ℝ) : Lifted := WithLp.toLp 2 ![a,b,c]
def lift (P : HalfSpace) : Lifted := tuple P.1 P.2.1 (P.1^2+P.2.1^2+(P.2.2:ℝ)^2)
def unlift (v : Lifted) : HalfSpace := (v 0,v 1,Real.toNNReal (sqrt (v 2-(v 0)^2-(v 1)^2)))
def distanceSq (a b : ℝ) (P : HalfSpace) := (P.1-a)^2+(P.2.1-b)^2+(P.2.2:ℝ)^2
def ballSignal (μ : Measure HalfSpace) (a b R : ℝ) := observable μ (distanceSq a b) (R^2)

theorem tuple_cont {X : Type*} [TopologicalSpace X] {a b c : X→ℝ}
    (A : Continuous a) (B : Continuous b) (C : Continuous c) :
    Continuous (fun x=>tuple (a x) (b x) (c x)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp
  apply continuous_pi; intro i; fin_cases i <;> first | exact A | exact B | exact C

theorem lift_cont : Continuous lift := by
  apply tuple_cont continuous_fst (continuous_fst.comp continuous_snd); fun_prop

theorem unlift_cont : Continuous unlift := by
  have K (i:Fin 3) : Continuous (fun x:Lifted=>x i) := PiLp.continuous_apply 2 _ i
  exact (K 0).prodMk ((K 1).prodMk (continuous_real_toNNReal.comp (((K 2).sub ((K 0).pow 2)).sub ((K 1).pow 2)).sqrt))

theorem measured_inverse (P : HalfSpace) : unlift (lift P)=P := by
  rcases P with ⟨x,y,z⟩; unfold unlift lift tuple
  change (x,y,(sqrt (x^2+y^2+(z:ℝ)^2-x^2-y^2)).toNNReal)=(x,y,z)
  rw [show x^2+y^2+(z:ℝ)^2-x^2-y^2=(z:ℝ)^2 by ring]; simp [Real.sqrt_sq_eq_abs,abs_of_nonneg (show 0≤(z:ℝ) from z.2)]

theorem distance_cont (a b : ℝ) : Continuous (distanceSq a b) := by unfold distanceSq; fun_prop

theorem distance_nonneg (a b : ℝ) (P : HalfSpace) : 0≤distanceSq a b P := by unfold distanceSq; positivity

theorem all_pushforwards {μ ν : Measure HalfSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ∀a b R,0<R→ballSignal μ a b R=ballSignal ν a b R) (a b : ℝ) :
    μ.map (distanceSq a b)=ν.map (distanceSq a b) := by
  apply pushforward_determined μ ν (distance_cont a b).measurable (distance_nonneg a b)
  intro s
  by_cases P : 0<s
  · have F:=H a b (sqrt s) (sqrt_pos.mpr P); simpa [ballSignal,sq_sqrt P.le] using F
  · rw [nonpositive_radius μ (distance_nonneg a b) (le_of_not_gt P),nonpositive_radius ν (distance_nonneg a b) (le_of_not_gt P)]

theorem polarize (u : Lifted) (k : u 2≠0) (P : HalfSpace) :
    ⟪lift P,u⟫=
      u 2*(distanceSq (-(u 0)/(2*u 2)) (-(u 1)/(2*u 2)) P-
        ((-(u 0)/(2*u 2))^2+(-(u 1)/(2*u 2))^2)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold lift tuple distanceSq dotProduct
  simp [Fin.sum_univ_succ,WithLp.ofLp_toLp]; field_simp [k]; ring

theorem projection_measure {μ ν : Measure HalfSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ∀a b R,0<R→ballSignal μ a b R=ballSignal ν a b R) (u : Lifted) (k : u 2≠0) :
    μ.map (fun x=>⟪lift x,u⟫)=ν.map (fun x=>⟪lift x,u⟫) := by
  let a:= -(u 0)/(2*u 2)
  let b:= -(u 1)/(2*u 2)
  let g:=fun s:ℝ=>u 2*(s-(a^2+b^2))
  have C : Measurable g := by unfold g; fun_prop
  have Z : (fun x=>⟪lift x,u⟫)=g ∘ distanceSq a b := by funext x; exact polarize u k x
  rw [Z,←Measure.map_map C (distance_cont a b).measurable,all_pushforwards H,Measure.map_map C (distance_cont a b).measurable]

theorem lift_identifiable {μ ν : Measure HalfSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ∀a b R,0<R→ballSignal μ a b R=ballSignal ν a b R) : μ.map lift=ν.map lift := by
  apply Measure.ext_of_charFun
  funext u
  have off (v : Lifted) (V : v 2≠0) :
      charFun (μ.map lift) v=charFun (ν.map lift) v := by
    rw [charFun_map_eq_charFun_map_inner_one (μ:=μ) lift_cont.aemeasurable,
      charFun_map_eq_charFun_map_inner_one (μ:=ν) lift_cont.aemeasurable,projection_measure H v V]
  by_cases Z : u 2=0
  · let line:=fun s:ℝ=>tuple (u 0) (u 1) s
    have C : Continuous line := tuple_cont continuous_const continuous_const continuous_id
    have J : EqOn (fun s=>charFun (μ.map lift) (line s)) (fun s=>charFun (ν.map lift) (line s)) (Ioi 0) :=
      fun s S=>off _ (show s≠0 from (show 0<s from S).ne')
    have X : line 0=u := by ext i; fin_cases i <;> first | rfl | exact Z.symm
    have cls := J.of_subset_closure (continuous_charFun.comp C).continuousOn
      (continuous_charFun.comp C).continuousOn (Ioi_subset_Ici_self) (by rw [closure_Ioi])
    have T:=cls (show (0:ℝ)∈Ici (0:ℝ) from by simp); simpa [X] using T
  · exact off u Z

theorem all_offcenter_balls_identify {μ ν : Measure HalfSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ∀a b R,0<R→ballSignal μ a b R=ballSignal ν a b R) : μ=ν := by
  have J:=congrArg (Measure.map unlift) (lift_identifiable H)
  rw [Measure.map_map unlift_cont.measurable lift_cont.measurable,Measure.map_map unlift_cont.measurable lift_cont.measurable] at J
  have E : unlift ∘ lift=id := by funext x; exact measured_inverse x
  simpa [E] using J

#print axioms lift_identifiable
#print axioms all_offcenter_balls_identify
end AdS4CFT3.BulkBallTomography
