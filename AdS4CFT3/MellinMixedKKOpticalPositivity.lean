import AdS4CFT3.MellinMixedKKPositiveEdgeData
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
/-!
# Infinite positivity tests for a candidate continuum OPE density

The true bulk edge data have a continuous moment measure supported on
the full interval [1/2,1]. This has stronger consequences than positive
Taylor coefficients: all localized difference tables are strictly
positive and the corresponding polynomial Hankel forms are positive
definite, not merely semidefinite. These tests apply to any CFT sequence
*if* it reproduces this optical density; no equality of the full CFT
distribution with the bulk prediction is assumed.
-/
namespace AdS4CFT3.MellinMixedKKOpticalPositivity
open Real Set Filter Finset MeasureTheory Polynomial
open scoped Interval
open MellinMixedKKOpticalMoments
open MellinMixedKKInwardJets (jet)
open MellinMixedKKPositiveEdgeData (actual_moments)
noncomputable section

/-- Forward differences with the sign chosen for an upper support
constraint u≤1 and a lower support constraint u≥1/2, respectively. -/
def upper (f:ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0,n=>f n
  | r+1,n=>upper f r n-upper f r (n+1)

def lower (f:ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0,n=>f n
  | s+1,n=>lower f s (n+1)-(1/2)*lower f s n

def localized (r s n:ℕ) : ℝ := lower (upper jet r) s n

def density (r s n:ℕ) (t:ℝ) : ℝ :=
  coord t^n*(1-coord t)^r*(coord t-1/2)^s

theorem continuous_density (r s n:ℕ) : Continuous (density r s n) := by
  unfold density
  exact ((coord_cont.pow n).mul ((continuous_const.sub coord_cont).pow r)).mul
    ((coord_cont.sub continuous_const).pow s)

theorem integrable_density (r s n:ℕ) :
    IntervalIntegrable (density r s n) volume 0 1 := (continuous_density ..).intervalIntegrable ..

theorem upper_integral (r n:ℕ) :
    upper jet r n=∫t in (0:ℝ)..1,density r 0 n t := by
  induction r generalizing n with
  | zero => simp [upper,actual_moments,moment,density]
  | succ r ih =>
    rw [upper,ih,ih,←intervalIntegral.integral_sub (integrable_density ..) (integrable_density ..)]
    apply intervalIntegral.integral_congr
    intro t ht
    simp [density,pow_succ]
    ring

/-- Simultaneous finite tests for both endpoints of the support. -/
theorem localized_integral (r s n:ℕ) :
    localized r s n=∫t in (0:ℝ)..1,density r s n t := by
  unfold localized
  induction s generalizing n with
  | zero => exact upper_integral r n
  | succ s ih =>
    rw [lower,ih,ih,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub (integrable_density ..) ((integrable_density ..).const_mul _)]
    apply intervalIntegral.integral_congr
    intro t ht;simp [density,pow_succ];ring

theorem local_nonneg {t:ℝ} (ht:t∈Icc (0:ℝ) 1) (r s n:ℕ) :
    0≤density r s n t := by
  obtain ⟨lo,hi⟩:=range_coord ht
  unfold density
  positivity [sub_nonneg.mpr hi,sub_nonneg.mpr lo,show 0≤coord t by linarith]

theorem local_pos {t:ℝ} (ht:t∈Ioo (0:ℝ) 1) (r s n:ℕ) :
    0<density r s n t := by
  obtain ⟨t0,t1⟩:=ht
  have diff:0<1-t^2:=by nlinarith [mul_pos t0 (sub_pos.mpr t1)]
  unfold density coord;positivity [show 0<1-(1+t^2)/2 by linarith,
    show 0<(1+t^2)/2-1/2 by nlinarith [sq_pos_of_pos t0] ]

/-- Strict even for arbitrarily high differences and shifts. -/
theorem strictly_positive (r s n:ℕ) : 0<localized r s n := by
  rw [localized_integral]
  apply intervalIntegral.integral_pos zero_lt_one (continuous_density ..).continuousOn
  · intro t ht;exact local_nonneg ⟨ht.1.le,ht.2⟩ ..
  · exact ⟨1/2,by constructor <;> norm_num,local_pos (by constructor <;> norm_num) ..⟩

/-- In particular successive derivative coefficients are strictly
between one half and one times their predecessor. -/
theorem neighbor (n:ℕ) : (1/2)*jet n < jet (n+1) ∧ jet (n+1)<jet n := by
  have l:=strictly_positive 0 1 n
  have u:=strictly_positive 1 0 n
  simp only [localized,lower,upper] at l u
  exact ⟨sub_pos.mp l,sub_pos.mp u⟩

/-- Every interior support point has an inverse on the real angular
mesh, so a nonzero polynomial cannot vanish at every admissible angle. -/
theorem witness {P:ℝ[X]} (hP:P≠0) :
    ∃t∈Ioo (0:ℝ) 1,P.eval (coord t) ≠ 0 := by
  have w:∃u∈Ioo (1/2:ℝ) 1, ¬P.IsRoot u := by
    by_contra! H
    exact (Ioo_infinite (show (1/2:ℝ)<1 by norm_num))
      ((finite_setOfPred_isRoot hP).subset (fun u hu=>H u hu))
  obtain ⟨u,hu,ne⟩:=w
  have lo:0<2*u-1:=by linarith [hu.1]
  refine ⟨sqrt (2*u-1),⟨sqrt_pos.mpr lo, (sqrt_lt' zero_lt_one).2 (by nlinarith [hu.2])⟩,?_⟩
  have eq:coord (sqrt (2*u-1))=u:=by unfold coord;rw [sq_sqrt lo.le];ring
  rw [eq];exact ne

/-- Strict positivity for a polynomial detector and any localized
Hankel shift. This rules out all finite-rank positive-mass quadratures as
an *exact all-orders* replacement for the physical charge distribution. -/
theorem detector_pos {P:ℝ[X]} (hP:P≠0) (r s n:ℕ) :
    0<∫t in (0:ℝ)..1,density r s n t*(P.eval (coord t))^2 := by
  have polyCont : Continuous (fun t=>P.eval (coord t)):=P.continuous.comp coord_cont
  apply intervalIntegral.integral_pos zero_lt_one ((continuous_density ..).mul (polyCont.pow 2)).continuousOn
  · intro t ht;exact mul_nonneg (local_nonneg ⟨ht.1.le,ht.2⟩ ..) (sq_nonneg _)
  · obtain ⟨t,ht,ne⟩:=witness hP
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,mul_pos (local_pos ht ..) (sq_pos_of_ne_zero ne)⟩

def sensor (v:ℕ→ℝ) (D:ℕ) : ℝ[X] := ∑i∈range D, C (v i)*X^i

theorem sensor_value (v:ℕ→ℝ) (D:ℕ) (x:ℝ) :
    (sensor v D).eval x = ∑i∈range D,v i*x^i := by simp only [sensor,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem detector_form (v:ℕ→ℝ) (D r s n:ℕ) :
    (∫t in (0:ℝ)..1,density r s n t*((sensor v D).eval (coord t))^2)=
    ∑i∈range D,∑j∈range D,(v i*v j)*localized r s (n+i+j) := by
  have E (t:ℝ) : density r s n t*((sensor v D).eval (coord t))^2 =
    ∑i∈range D,∑j∈range D,(v i*v j)*density r s (n+i+j) t := by
    rw [sensor_value,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl;intro i hi
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl;intro j hj
    unfold density;rw [pow_add,pow_add];ring
  simp_rw [E]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl;intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl;intro j hj
      rw [intervalIntegral.integral_const_mul,localized_integral]
    · intro j hj;exact (integrable_density ..).const_mul _
  · intro i hi
    exact (continuous_finsetSum _ (fun j hj=>continuous_const.mul (continuous_density ..))).intervalIntegrable ..

/-- Positive-definite Hankel form in the measured inward data. -/
theorem hankel_pos {v:ℕ→ℝ} {D:ℕ} (h:sensor v D≠0) (r s n:ℕ) :
    0 < ∑i∈range D,∑j∈range D,(v i*v j)*localized r s (n+i+j) := by
  rw [←detector_form]
  exact detector_pos h ..

#print axioms strictly_positive
#print axioms hankel_pos
end
end AdS4CFT3.MellinMixedKKOpticalPositivity
