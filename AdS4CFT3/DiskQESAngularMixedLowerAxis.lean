import AdS4CFT3.DiskQESAngularMixedCubicProjection

/-!
# True regular-axis coefficients of the three lower signed mixed channels

In a regular branch triple the difference-frequency quadratic
contraction carries one inverse gap, whereas the sum contraction
cancels it exactly. The actual lower-frequency Euler sources
all have the form B_T/(1-t²)² times a rational numerator smooth
at the axis (T=n+m+k). The source coefficients include the
correct signed angular divergence terms. This is the analytic
input for full finite superposition weighted Green integrability.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk AnnularRT Harmonic

def mixedAxisPlusPoly (n m t : ℝ) :=
  (n+t)*(m+t)*t^2+(1+n*t)*(1+m*t)
def mixedAxisPlusPolyJet (n m t : ℝ) :=
  (n+m+2*t)*t^2+2*t*(n+t)*(m+t)+n*(1+m*t)+m*(1+n*t)
def mixedAltF (n m k t : ℝ) := (k+t)/t*mixedAxisPlusPoly n m t
def mixedAltFJet (n m k t : ℝ) := -k/t^2*mixedAxisPlusPoly n m t+(k+t)/t*mixedAxisPlusPolyJet n m t
def mixedAltG (n m k t : ℝ) := (1+k*t)/t^2*mixedAxisPlusPoly n m t
def mixedSumG (n m k t : ℝ) := (1+k*t)/t^2*mixedAxisPoly n m t
def mixedAltPlusFactor (n m k t : ℝ) :=
  axisGap t*mixedAltFJet n m k t+(2*t-(n+m+k))*mixedAltF n m k t+
    (n-m+k)*mixedAltG n m k t
def mixedAltMinusFactor (n m k t : ℝ) :=
  axisGap t*mixedAltFJet n m k t+(2*t-(n+m+k))*mixedAltF n m k t-
    (n-m-k)*mixedAltG n m k t
def mixedSumMinusFactor (n m k t : ℝ) :=
  axisGap t*(axisGap t*mixedAxisJet n m k t-(n+m+k)*mixedAxisF n m k t-
    (n+m-k)*mixedSumG n m k t)

theorem mixed_pair_difference_exact (n m c d : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    mixedPairDifference n m (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x) t=
      c*d*n*m*B (n+m) t*mixedAxisPlusPoly n m t/(1-t^2) := by
  unfold mixedPairDifference ang U vel mixedAxisPlusPoly
  rw [regular_B_add n m T]
  field_simp [(gap T.1.le T.2).ne'] <;>ring

theorem mixed_regular_alt_radial (n m k c d e : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    mixedAltRadial n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x) t=
      (c*d*e*n*m*k/8)*mixedAltF n m k t*B (n+m+k) t/axisGap t := by
  unfold mixedAltRadial
  rw [mixed_pair_difference_exact n m c d T,regular_B_add (n+m) k T]
  unfold radialWeight ang vel mixedAltF axisGap
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem mixed_regular_alt_angular (n m k c d e : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    mixedAltAngular n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x) t=
      (c*d*e*n*m*k/8)*mixedAltG n m k t*B (n+m+k) t/(axisGap t)^2 := by
  unfold mixedAltAngular
  rw [mixed_pair_difference_exact n m c d T,regular_B_add (n+m) k T]
  unfold angularWeight ang U mixedAltG axisGap
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem mixed_axis_plus_poly_d (n m t : ℝ):
    HasDerivAt (mixedAxisPlusPoly n m) (mixedAxisPlusPolyJet n m t) t := by
  have D:=hasDerivAt_id' t
  have A:=((D.const_add n).fun_mul (D.const_add m)).fun_mul (D.fun_pow 2)
  have B:=((D.const_mul n).const_add 1).fun_mul ((D.const_mul m).const_add 1)
  unfold mixedAxisPlusPoly mixedAxisPlusPolyJet
  apply (A.fun_add B).congr_deriv;ring

theorem mixed_alt_F_d (n m k : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (mixedAltF n m k) (mixedAltFJet n m k t) t := by
  have D:=hasDerivAt_id' t
  unfold mixedAltF mixedAltFJet
  apply (((D.const_add k).fun_div D T.1.ne').fun_mul (mixed_axis_plus_poly_d n m t)).congr_deriv
  field_simp [T.1.ne'] <;>ring

theorem mixed_alt_radial_d (n m k c d e : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (mixedAltRadial n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x))
      ((c*d*e*n*m*k/8)*(axisGap t*mixedAltFJet n m k t+(2*t-(n+m+k))*mixedAltF n m k t)*
        B (n+m+k) t/(axisGap t)^2) t := by
  have D:=(((mixed_alt_F_d n m k T).fun_mul (BD (n+m+k) T.1.le T.2)).const_mul (c*d*e*n*m*k/8)).fun_div
    (axis_gap_d t) (gap T.1.le T.2).ne'
  apply (D.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    rw [mixed_regular_alt_radial n m k c d e X];ring
  · unfold axisGap
    field_simp [(gap T.1.le T.2).ne'] <;>ring

theorem mixed_regular_difference_sources (n m k c d e : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    mixedDifferencePlusSource n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x) t=
      (c*d*e*n*m*k/8)*mixedAltPlusFactor n m k t*B (n+m+k) t/(axisGap t)^2 ∧
    mixedDifferenceMinusSource n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x) t=
      (c*d*e*n*m*k/8)*mixedAltMinusFactor n m k t*B (n+m+k) t/(axisGap t)^2 := by
  constructor
  · unfold mixedDifferencePlusSource
    rw [(mixed_alt_radial_d n m k c d e T).deriv,mixed_regular_alt_angular n m k c d e T]
    unfold mixedAltPlusFactor;ring
  · unfold mixedDifferenceMinusSource
    rw [(mixed_alt_radial_d n m k c d e T).deriv,mixed_regular_alt_angular n m k c d e T]
    unfold mixedAltMinusFactor;ring

theorem mixed_regular_sum_minus_source (n m k c d e : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    mixedMinusSource n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x) t=
      -(c*d*e*n*m*k/8)*mixedSumMinusFactor n m k t*B (n+m+k) t/(axisGap t)^2 := by
  have D:=((mixed_axis_F_d n m k T).fun_mul (BD (n+m+k) T.1.le T.2)).const_mul (-(c*d*e*n*m*k/8))
  have E:deriv (mixedMaxRadial n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x)) t=
      deriv (fun x=> -(c*d*e*n*m*k/8)*(mixedAxisF n m k x*B (n+m+k) x)) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    rw [mixed_regular_max_radial n m k c d e X];ring
  unfold mixedMinusSource
  rw [E,D.deriv,mixed_regular_max_angular n m k c d e T]
  unfold mixedSumMinusFactor mixedSumG axisGap
  field_simp [(gap T.1.le T.2).ne'] <;>ring

theorem mixed_lower_factor_continuity (n m k : ℝ):
    ContinuousAt (mixedAltPlusFactor n m k) 1 ∧
      ContinuousAt (mixedAltMinusFactor n m k) 1 ∧
      ContinuousAt (mixedSumMinusFactor n m k) 1 := by
  unfold mixedAltPlusFactor mixedAltMinusFactor mixedSumMinusFactor mixedAltFJet mixedAltF mixedAltG
    mixedAxisPlusPoly mixedAxisPlusPolyJet mixedAxisF mixedAxisJet mixedSumG mixedAxisPoly axisGap
  exact ⟨by fun_prop (disch:=norm_num),by fun_prop (disch:=norm_num),by fun_prop (disch:=norm_num)⟩

#print axioms mixed_regular_difference_sources
#print axioms mixed_regular_sum_minus_source
#print axioms mixed_lower_factor_continuity
end AdS4CFT3.DiskQES.Angular
