import AdS4CFT3.AnnularRTRegularCoareaPatch

/-!
# Unsigned coarea across positive and negative angle orientations

A patch may turn back around the angle axis. On decreasing rows the
negative angular Jacobian cancels the reversed integration limits; it
must not subtract the area of an extra sheet. A finite patch can use
different regular orientations on different rows.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

structure DecreasingRow (z : ℝ→PolarJet) (l r : ℝ) where
  ordered : l≤r
  continuous : ContinuousOn (fun x=>(z x).angle) (Icc l r)
  derivative : ∀x∈Ioo l r,HasDerivAt (fun x=>(z x).angle) (z x).φx x
  negative : ∀x∈Ioo l r,(z x).φx<0
  interiorHeight : ∀x∈Ioo l r,(z x).t∈Ioo (0:ℝ) 1

theorem row_is_strict_anti {z : ℝ→PolarJet} {l r : ℝ} (S : DecreasingRow z l r) :
    StrictAntiOn (fun x=>(z x).angle) (Icc l r) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) S.continuous
  intro x X; rw [interior_Icc] at X; rw [(S.derivative x X).deriv]; exact S.negative x X

theorem decreasing_integral {z : ℝ→PolarJet} {l r : ℝ} (S : DecreasingRow z l r) :
    (∫x in l..r,(z x).area)=∫θ in (z r).angle..(z l).angle,rowLevel z l r θ := by
  let f := fun x=>(z x).angle
  let g := rowLevel z l r
  have C : ContinuousOn f (uIcc l r) := by rw [uIcc_of_le S.ordered]; exact S.continuous
  have J := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g:=g) (f':=fun x=>(z x).φx) C
    (fun x X=>S.derivative x (by rwa [min_eq_left S.ordered,max_eq_right S.ordered] at X))
    (fun x X=>(S.negative x (by rwa [min_eq_left S.ordered,max_eq_right S.ordered] at X)).le)
  have E : (∫x in l..r,(z x).area)=∫x in l..r,-((g ∘ f) x*(z x).φx) := by
    simp only [intervalIntegral.integral_of_le S.ordered,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo; intro x X
    have xi := row_inverse_at (row_is_strict_anti S).injOn (Ioo_subset_Icc_self X)
    change (z x).area= -((g ∘ f) x*(z x).φx)
    rw [exact_angle_jacobian _ (S.interiorHeight x X) (S.negative x X).ne,abs_of_neg (S.negative x X)]
    change -(z x).φx*(z x).atAngle= -((z (rowInverse (fun x=>(z x).angle) (Icc l r) ((z x).angle))).atAngle*(z x).φx)
    rw [xi]; ring
  rw [E,intervalIntegral.integral_neg,J,intervalIntegral.integral_symm,neg_neg]

def bothOrientations (z : ℝ→PolarJet) (l r : ℝ) : ℝ→ℝ :=
  (Ioc (min (z l).angle (z r).angle) (max (z l).angle (z r).angle)).indicator (rowLevel z l r)

theorem signed_row_substitution {z : ℝ→PolarJet} {l r : ℝ} (H : IncreasingRow z l r ∨ DecreasingRow z l r) :
    (∫x in l..r,(z x).area)=∫θ,bothOrientations z l r θ := by
  rcases H with S|S
  · have E := (row_is_strict S).monotoneOn (left_mem_Icc.mpr S.ordered) (right_mem_Icc.mpr S.ordered) S.ordered
    simpa only [bothOrientations,min_eq_left E,max_eq_right E,supportedRow] using row_area_as_full_angle S
  · have E := (row_is_strict_anti S).antitoneOn (left_mem_Icc.mpr S.ordered) (right_mem_Icc.mpr S.ordered) S.ordered
    rw [decreasing_integral S,intervalIntegral.integral_of_le E,bothOrientations,min_eq_right E,max_eq_left E,
      integral_indicator measurableSet_Ioc]

structure PolarMap where
  t : ℝ→ℝ→ℝ
  u : ℝ→ℝ→ℝ
  θ : ℝ→ℝ→ℝ

def PolarMap.jet (m : PolarMap) (s x : ℝ) : PolarJet :=
  ⟨m.t s x,m.u s x,m.θ s x,deriv (fun y=>m.t y x) s,deriv (fun y=>m.u y x) s,deriv (fun y=>m.θ y x) s,
    deriv (m.t s) x,deriv (m.u s) x,deriv (m.θ s) x⟩

def PolarMap.immersed (m : PolarMap) (s x : ℝ) := polarPoint (m.t s x) (m.u s x) (m.θ s x)

theorem actual_parameter_tangents {m : PolarMap} {s x : ℝ} (I : m.t s x∈Ioo (0:ℝ) 1)
    (ts : DifferentiableAt ℝ (fun y=>m.t y x) s) (us : DifferentiableAt ℝ (fun y=>m.u y x) s)
    (ks : DifferentiableAt ℝ (fun y=>m.θ y x) s) (tx : DifferentiableAt ℝ (m.t s) x)
    (ux : DifferentiableAt ℝ (m.u s) x) (kx : DifferentiableAt ℝ (m.θ s) x) :
    VelocityAt (fun y=>m.immersed y x) (polarTangent (m.t s x) (m.u s x) (m.θ s x) (m.jet s x).ts (m.jet s x).us (m.jet s x).φs) s ∧
    VelocityAt (m.immersed s) (polarTangent (m.t s x) (m.u s x) (m.θ s x) (m.jet s x).tx (m.jet s x).ux (m.jet s x).φx) x :=
  ⟨true_polar_tangent I ts.hasDerivAt us.hasDerivAt ks.hasDerivAt,
   true_polar_tangent I tx.hasDerivAt ux.hasDerivAt kx.hasDerivAt⟩

structure MonotonePolarPatch where
  map : PolarMap
  lo : ℝ
  hi : ℝ
  ordered : lo≤hi
  start : ℝ→ℝ
  stop : ℝ→ℝ
  rows : ∀s∈Ioc lo hi,IncreasingRow (map.jet s) (start s) (stop s) ∨ DecreasingRow (map.jet s) (start s) (stop s)
  integrable : Integrable (Function.uncurry (fun s=>bothOrientations (map.jet s) (start s) (stop s)))
    ((volume.restrict (Ioc lo hi)).prod volume)

def MonotonePolarPatch.originalArea (m : MonotonePolarPatch) :=
  ∫s in m.lo..m.hi,(∫x in m.start s..m.stop s,(m.map.jet s x).area)
def MonotonePolarPatch.levelArea (m : MonotonePolarPatch) (θ : ℝ) :=
  ∫s in m.lo..m.hi,bothOrientations (m.map.jet s) (m.start s) (m.stop s) θ

theorem MonotonePolarPatch.actual_coarea (m : MonotonePolarPatch) : m.originalArea=∫θ,m.levelArea θ := by
  unfold originalArea levelArea; simp only [intervalIntegral.integral_of_le m.ordered]
  calc (∫s in Ioc m.lo m.hi,(∫x in m.start s..m.stop s,(m.map.jet s x).area))=
      ∫s in Ioc m.lo m.hi,(∫θ,bothOrientations (m.map.jet s) (m.start s) (m.stop s) θ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s S; exact signed_row_substitution (m.rows s S)
    _ = _ := integral_integral_swap m.integrable

theorem MonotonePolarPatch.level_integrable (m : MonotonePolarPatch) : Integrable m.levelArea := by
  have h := m.integrable.integral_prod_right
  change Integrable (fun θ=>∫s in m.lo..m.hi,bothOrientations (m.map.jet s) (m.start s) (m.stop s) θ)
  simp_rw [intervalIntegral.integral_of_le m.ordered]; exact h

#print axioms MonotonePolarPatch.actual_coarea
#print axioms actual_parameter_tangents
end AdS4CFT3.AnnularRT
