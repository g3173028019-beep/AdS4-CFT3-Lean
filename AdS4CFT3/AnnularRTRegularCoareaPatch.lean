import AdS4CFT3.AnnularRTCoareaJacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Deriving coarea on regular surface charts by an actual substitution

A surface patch is initially given in *arbitrary* angular coordinates.
Its complete H³ Gram determinant is transformed under the local coordinate
change (s,x)↦(s,φ). A monotone row admits an inverse on its image; only
the original derivative, not an assumed formula for the integrated
mass, enters the one-dimensional substitution. Reordering the two
integrals then recovers the angular level-set area via Fubini.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

structure PolarJet where
  t : ℝ
  u : ℝ
  angle : ℝ
  ts : ℝ
  us : ℝ
  φs : ℝ
  tx : ℝ
  ux : ℝ
  φx : ℝ

def PolarJet.area (j : PolarJet) := areaGram (polarPoint j.t j.u j.angle)
  (polarTangent j.t j.u j.angle j.ts j.us j.φs) (polarTangent j.t j.u j.angle j.tx j.ux j.φx)
def PolarJet.atAngle (j : PolarJet) := angleCost j.t (j.ts-j.φs*j.tx/j.φx) (j.us-j.φs*j.ux/j.φx) (j.tx/j.φx) (j.ux/j.φx)

theorem exact_angle_jacobian (z : PolarJet) (I : z.t∈Ioo (0:ℝ) 1) (J : z.φx≠0) :
    z.area=|z.φx| *z.atAngle := by
  unfold PolarJet.area; rw [true_full_polar_area I]
  have h : fullPolarGram z.t z.ts z.us z.φs z.tx z.ux z.φx=z.φx^2*
      angularGram z.t (z.ts-z.φs*z.tx/z.φx) (z.us-z.φs*z.ux/z.φx) (z.tx/z.φx) (z.ux/z.φx) := by
    unfold fullPolarGram polarMinor angularGram; field_simp [J,(ang_pos I).ne'] <;> ring
  rw [h,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]; unfold PolarJet.atAngle angleCost; ring

def rowInverse (f : ℝ→ℝ) (K : Set ℝ) (θ : ℝ) : ℝ := by
  classical
  exact if h : ∃x∈K,f x=θ then Classical.choose h else 0

theorem row_inverse_at {f : ℝ→ℝ} {K : Set ℝ} (mono : Set.InjOn f K) {x : ℝ} (X : x∈K) :
    rowInverse f K (f x)=x := by
  have ex : ∃a∈K,f a=f x := ⟨x,X,rfl⟩
  rw [rowInverse,dif_pos ex]; exact mono (Classical.choose_spec ex).1 X (Classical.choose_spec ex).2

def rowLevel (z : ℝ→PolarJet) (l r θ : ℝ) := (z (rowInverse (fun x=>(z x).angle) (Icc l r) θ)).atAngle

structure IncreasingRow (z : ℝ→PolarJet) (l r : ℝ) where
  ordered : l≤r
  continuous : ContinuousOn (fun x=>(z x).angle) (Icc l r)
  derivative : ∀x∈Ioo l r,HasDerivAt (fun x=>(z x).angle) (z x).φx x
  positive : ∀x∈Ioo l r,0<(z x).φx
  interiorHeight : ∀x∈Ioo l r,(z x).t∈Ioo (0:ℝ) 1

theorem row_is_strict {z : ℝ→PolarJet} {l r : ℝ} (S : IncreasingRow z l r) :
    StrictMonoOn (fun x=>(z x).angle) (Icc l r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) S.continuous
  intro x X; rw [interior_Icc] at X; rw [(S.derivative x X).deriv]; exact S.positive x X

theorem raw_to_level_integral {z : ℝ→PolarJet} {l r : ℝ} (S : IncreasingRow z l r) :
    (∫x in l..r,(z x).area)=∫θ in (z l).angle..(z r).angle,rowLevel z l r θ := by
  let f := fun x=>(z x).angle
  let g := rowLevel z l r
  have C : ContinuousOn f (uIcc l r) := by rw [uIcc_of_le S.ordered]; exact S.continuous
  have J := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g:=g) (f':=fun x=>(z x).φx) C
    (fun x X=>S.derivative x (by rwa [min_eq_left S.ordered,max_eq_right S.ordered] at X))
    (fun x X=>(S.positive x (by rwa [min_eq_left S.ordered,max_eq_right S.ordered] at X)).le)
  rw [←J]
  simp only [intervalIntegral.integral_of_le S.ordered,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x X
  have xi := row_inverse_at (row_is_strict S).injOn (Ioo_subset_Icc_self X)
  change (z x).area=(g ∘ f) x*(z x).φx
  rw [exact_angle_jacobian _ (S.interiorHeight x X) (S.positive x X).ne',abs_of_pos (S.positive x X)]
  change (z x).φx*(z x).atAngle=(z (rowInverse (fun x=>(z x).angle) (Icc l r) ((z x).angle))).atAngle*(z x).φx
  rw [xi,mul_comm]

def supportedRow (z : ℝ→PolarJet) (l r : ℝ) : ℝ→ℝ :=
  (Ioc (z l).angle (z r).angle).indicator (rowLevel z l r)

theorem row_area_as_full_angle {z : ℝ→PolarJet} {l r : ℝ} (S : IncreasingRow z l r) :
    (∫x in l..r,(z x).area)=∫θ,supportedRow z l r θ := by
  have ord := (row_is_strict S).monotoneOn (left_mem_Icc.mpr S.ordered) (right_mem_Icc.mpr S.ordered) S.ordered
  rw [raw_to_level_integral S,intervalIntegral.integral_of_le ord,supportedRow,integral_indicator measurableSet_Ioc]

theorem coarea_positive_patch {Z : ℝ→ℝ→PolarJet} {a b : ℝ} (ab : a≤b) (l r : ℝ→ℝ)
    (row : ∀s∈Ioc a b,IncreasingRow (Z s) (l s) (r s))
    (integrable : Integrable (Function.uncurry (fun s=>supportedRow (Z s) (l s) (r s)))
      ((volume.restrict (Ioc a b)).prod volume)) :
    (∫s in a..b,(∫x in l s..r s,(Z s x).area))=
      ∫θ,(∫s in a..b,supportedRow (Z s) (l s) (r s) θ) := by
  simp only [intervalIntegral.integral_of_le ab]
  calc (∫s in Ioc a b,(∫x in l s..r s,(Z s x).area))=
      ∫s in Ioc a b,(∫θ,supportedRow (Z s) (l s) (r s) θ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s S; exact row_area_as_full_angle (row s S)
    _ = _ := integral_integral_swap integrable

#print axioms exact_angle_jacobian
#print axioms coarea_positive_patch
end AdS4CFT3.AnnularRT
