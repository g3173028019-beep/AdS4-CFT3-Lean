import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
/-!
# Exact integrated weight of the physical edge remainder

The angular error in x space is weighted by x⁵(1−x)^N. Its integral
over any bin is bounded by its integral over the full unit interval.
The latter is an elementary beta integral whose six denominator factors
are all retained. The calculation uses finite-degree polynomials and
integration by parts via the fundamental theorem of calculus, including
the N=0 edge case.
-/
namespace AdS4CFT3.MellinMixedKKOpticalBetaRemainder
open Real Set Filter MeasureTheory Finset
open scoped Interval Topology
noncomputable section

def weight (m n:ℕ) (x:ℝ):ℝ:=x^m*(1-x)^n
def beta (m n:ℕ):ℝ:=∫x in (0:ℝ)..1,weight m n x

theorem cont (m n:ℕ):Continuous (weight m n):=by unfold weight;fun_prop

theorem integrable (m n:ℕ) (a b:ℝ):IntervalIntegrable (weight m n) volume a b:=
  (cont m n).intervalIntegrable ..

theorem zero_row (n:ℕ):beta 0 n=1/((n:ℝ)+1) := by
  have D (x:ℝ) : HasDerivAt (fun x:ℝ=>(1-x)^(n+1))
      (-((n:ℝ)+1)*weight 0 n x) x := by
    have u : HasDerivAt (fun x:ℝ=>1-x) (-1) x := (hasDerivAt_id x).const_sub 1
    convert u.pow (n+1) using 1
    · simp [Pi.pow_apply,weight];ring
  have B:IntervalIntegrable (fun x:ℝ=>(-((n:ℝ)+1))*weight 0 n x) volume 0 1:=
    (integrable 0 n 0 1).const_mul _
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun x _=>D x) B
  rw [intervalIntegral.integral_const_mul] at F
  simp only [sub_self,zero_pow (Nat.succ_ne_zero n),sub_zero,one_pow,zero_sub] at F
  unfold beta
  apply (eq_div_iff (by positivity)).2
  linarith

theorem recurrence (m n:ℕ) :
    beta (m+1) n=((m:ℝ)+1)/((n:ℝ)+1)*beta m (n+1) := by
  have D (x:ℝ) : HasDerivAt (weight (m+1) (n+1))
       (((m:ℝ)+1)*weight m (n+1) x-((n:ℝ)+1)*weight (m+1) n x) x := by
    have u:HasDerivAt (fun x:ℝ=>1-x) (-1) x := (hasDerivAt_id x).const_sub 1
    have a:=(hasDerivAt_pow (m+1) x).mul (u.pow (n+1))
    convert a using 1
    · funext t;simp only [weight,Pi.mul_apply,Pi.pow_apply]
    · simp [weight,Pi.pow_apply];ring
  have A:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun x _=>D x) (((integrable m (n+1) 0 1).const_mul _).sub
      ((integrable (m+1) n 0 1).const_mul _))
  rw [intervalIntegral.integral_sub ((integrable m (n+1) 0 1).const_mul _)
    ((integrable (m+1) n 0 1).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at A
  have e:((m:ℝ)+1)*beta m (n+1)-((n:ℝ)+1)*beta (m+1) n=0:=by
    simpa only [beta,weight,one_pow,sub_self,zero_pow (Nat.succ_ne_zero _),mul_zero,
      sub_zero,zero_mul] using A
  field_simp (disch:=positivity)
  linarith

/-- The exact optical window majorant. -/
def fifth (N:ℕ):ℝ:=120/(((N:ℝ)+1)*(N+2)*(N+3)*(N+4)*(N+5)*(N+6))

theorem fifth_exact (N:ℕ):beta 5 N=fifth N := by
  rw [recurrence 4,recurrence 3,recurrence 2,recurrence 1,recurrence 0,zero_row]
  unfold fifth
  push_cast
  field_simp (disch:=positivity)
  ring

theorem positive (N:ℕ):0<fifth N:=by unfold fifth;positivity

/-- One bin (including a bin which shrinks or approaches an endpoint)
does not cost an extra factor in the resolution. -/
theorem bin_le {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) (N:ℕ) :
    (∫x in a..b,weight 5 N x)≤fifth N := by
  rw [←fifth_exact];unfold beta
  have A:=intervalIntegral.integral_add_adjacent_intervals (integrable 5 N 0 a) (integrable 5 N a b)
  have B:=intervalIntegral.integral_add_adjacent_intervals (integrable 5 N 0 b) (integrable 5 N b 1)
  have plus {u v:ℝ} (lo:0≤u) (ord:u≤v) (hi:v≤1) :
      0≤∫x in u..v,weight 5 N x := by
    apply intervalIntegral.integral_nonneg ord;intro x hx
    unfold weight;positivity [lo.trans hx.1,sub_nonneg.mpr (hx.2.trans hi)]
  linarith [plus (le_refl (0:ℝ)) ha (hab.trans hb),plus (ha.trans hab) hb le_rfl]

theorem sixth_order (N:ℕ) :
    fifth N≤120/((N:ℝ)+1)^6 := by
  unfold fifth
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have h:(N:ℝ)≥0:=by positivity
  nlinarith [pow_nonneg h 2,pow_nonneg h 3,pow_nonneg h 4,pow_nonneg h 5]

#print axioms fifth_exact
#print axioms bin_le
end
end AdS4CFT3.MellinMixedKKOpticalBetaRemainder
