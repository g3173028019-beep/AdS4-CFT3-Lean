import AdS4CFT3.MellinMixedKKInwardJets
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# Positive charge-moment representation of the exact mixed optical density

In the physical inward coordinate h=1−x the preceding binomial transform
has alternating summands, so positivity and convergence are not automatic.
For every 0<x<1 the *same* angular integral can be rewritten as

  R(x)/(7/8) = ∫₀¹ [1−h (1+t²)/2]⁻¹ dt.

This is a Stieltjes-type transform of a fixed unit mass on [1/2,1].
The proof uses a real antiderivative on a nonsingular compact mesh and
the actual logarithmic optical ratio. In particular the moments cannot
be chosen to fit finite-twist data.
-/
namespace AdS4CFT3.MellinMixedKKOpticalMoments
open Real Set Filter Finset MeasureTheory
open scoped Interval Topology
open MellinMixedKKAllEdgeOrders (y q ratio)
open MellinMixedKKInwardJets (h)
noncomputable section

def coord (t:ℝ) : ℝ := (1+t^2)/2
def kernel (x t:ℝ) : ℝ := 1/(1-h x*coord t)

def omega (x:ℝ) : ℝ := y x/(1+x)
def primitive (x t:ℝ) : ℝ :=
  (log (1+omega x*t)-log (1-omega x*t))/y x

theorem range_coord {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    1/2 ≤ coord t ∧ coord t ≤ 1 := by
  obtain ⟨t0,t1⟩:=ht
  unfold coord
  constructor <;> nlinarith [sq_nonneg t,mul_nonneg t0 (sub_nonneg.mpr t1)]

theorem denominator {x t:ℝ} (hx:0<x) (hu:x<1) (ht:t∈Icc (0:ℝ) 1) :
    0<1-h x*coord t := by
  obtain ⟨_,v⟩:=range_coord ht
  have l:=mul_le_mul_of_nonneg_left v (show 0≤h x by unfold h;linarith)
  unfold h at *;linarith

theorem omega_range {x:ℝ} (hx:0<x) (hu:x<1) : 0<omega x ∧ omega x<1 := by
  obtain ⟨yp,yl,_⟩:=MellinMixedKKAllEdgeOrders.ydomain hx hu
  unfold omega;refine ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith)⟩

theorem omega_sq {x:ℝ} (hx:0<x) (hu:x<1) : omega x^2 = (1-x)/(1+x) := by
  obtain ⟨_,_,hy⟩:=MellinMixedKKAllEdgeOrders.ydomain hx hu
  unfold omega;rw [div_pow,hy];unfold q
  field_simp (disch:=positivity);ring

theorem rat_derivative {x t:ℝ} (hx:0<x) (hu:x<1) (ht:t∈Icc (0:ℝ) 1) :
    (omega x/(1+omega x*t) - (-omega x)/(1-omega x*t))/y x=kernel x t := by
  have yr:=(MellinMixedKKAllEdgeOrders.ydomain hx hu).1
  obtain ⟨sp,sl⟩:=omega_range hx hu
  have st:omega x*t<1:=lt_of_le_of_lt (mul_le_of_le_one_right sp.le ht.2) sl
  have h1:0<1+omega x*t:=by positivity [ht.1]
  have h2:0<1-omega x*t:=by linarith
  have h3:=denominator hx hu ht
  unfold kernel
  field_simp [h1.ne',h2.ne',h3.ne',yr.ne']
  have O:omega x*(1+x)=y x:=div_mul_cancel₀ _ (by positivity)
  have S:omega x^2*(1+x)=1-x:=(eq_div_iff (by positivity)).1 (omega_sq hx hu)
  rw [←O]
  unfold h coord
  linear_combination (omega x*t^2)*S

theorem derivative {x t:ℝ} (hx:0<x) (hu:x<1) (ht:t∈Icc (0:ℝ) 1) :
    HasDerivAt (primitive x) (kernel x t) t := by
  obtain ⟨sp,sl⟩:=omega_range hx hu
  have st:omega x*t<1:=lt_of_le_of_lt (mul_le_of_le_one_right sp.le ht.2) sl
  have plus:1+omega x*t≠0:=by positivity [ht.1]
  have minus:1-omega x*t≠0:=by linarith
  have L : HasDerivAt (fun t:ℝ=>omega x*t) (omega x) t:=by
    simpa using (hasDerivAt_id t).const_mul (omega x)
  unfold primitive
  simpa only [Pi.sub_apply,rat_derivative hx hu ht] using
    ((((L.const_add 1).log plus).sub ((L.const_sub 1).log minus)).div_const (y x))

theorem cont_kernel {x:ℝ} (hx:0<x) (hu:x<1) :
    ContinuousOn (kernel x) (uIcc (0:ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have dd:Continuous (fun t:ℝ=>1-h x*coord t):=by unfold coord;fun_prop
  exact (continuous_const.continuousOn.div dd.continuousOn (fun t ht=>(denominator hx hu ht).ne'))

theorem log_endpoint {x:ℝ} (hx:0<x) (hu:x<1) :
    log (1+omega x)-log (1-omega x)=log (1+y x)-log x := by
  obtain ⟨yr,_,ys⟩:=MellinMixedKKAllEdgeOrders.ydomain hx hu
  obtain ⟨sp,sl⟩:=omega_range hx hu
  rw [←log_div (by positivity) (by linarith),←log_div (by positivity) hx.ne']
  congr 1
  have W:0<1-omega x:=by linarith
  apply (div_eq_div_iff W.ne' hx.ne').2
  unfold omega q at *
  field_simp (disch:=positivity)
  nlinarith

theorem true_ratio {x:ℝ} (hx:0<x) (hu:x<1) :
    ratio x/(7/8)=(log (1+y x)-log x)/y x := by
  have yp:=(MellinMixedKKAllEdgeOrders.ydomain hx hu).1
  change (224/(5*π)*x^6*(log (1+y x)-log x)/
    (256/(5*π)*(x^6*y x)))/(7/8)=_
  field_simp [yp.ne',hx.ne',pi_pos.ne'];ring

/-- An exact positive transform on the whole physical charge interval,
stronger than an equality of formal series at the edge. -/
theorem stieltjes {x:ℝ} (hx:0<x) (hu:x<1) :
    ratio x/(7/8)=∫t in (0:ℝ)..1,kernel x t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=>derivative hx hu (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    (cont_kernel hx hu).intervalIntegrable]
  simp only [primitive,mul_one,mul_zero,add_zero,sub_zero,log_one,sub_self,
    zero_div,log_endpoint hx hu,true_ratio hx hu]

/-- Compact-support moments proposed by the optical transform. Their
nonnegativity follows from the measure, not from formal coefficients. -/
def moment (n:ℕ):ℝ := ∫t in (0:ℝ)..1,(coord t)^n

def tailMoment (x:ℝ) (n:ℕ):ℝ := ∫t in (0:ℝ)..1,coord t^n*kernel x t

theorem coord_cont:Continuous coord:=by unfold coord;fun_prop
theorem moment_nonneg (n:ℕ):0≤moment n:=by
  apply intervalIntegral.integral_nonneg_of_forall zero_le_one
  intro t;unfold coord;positivity

/-- Exact finite geometric series before integration. No endpoint or
sum/integral exchange is hidden in the remainder. -/
theorem split_kernel {x t:ℝ} (hx:0<x) (hu:x<1) (ht:t∈Icc (0:ℝ) 1) (N:ℕ) :
    kernel x t = ∑k∈range N,(h x)^k*(coord t)^k +
      (h x)^N*(coord t)^N*kernel x t := by
  have den:=denominator hx hu ht
  simp_rw [←mul_pow]
  have G:=geom_sum_mul (h x*coord t) N
  unfold kernel
  field_simp [den.ne']
  linarith

/-- The complete optical cut with its N-term inward expansion and
exact positive weighted-integral remainder. -/
theorem finite_split {x:ℝ} (hx:0<x) (hu:x<1) (N:ℕ) :
    ratio x/(7/8) = ∑j∈range N, (h x)^j*moment j + (h x)^N*tailMoment x N := by
  rw [stieltjes hx hu]
  have e : (∫t in (0:ℝ)..1,kernel x t)=
    ∫t in (0:ℝ)..1,(∑k∈range N,(h x)^k*(coord t)^k)+(h x)^N*((coord t)^N*kernel x t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    simpa only [mul_assoc] using split_kernel hx hu (by rwa [Set.uIcc_of_le zero_le_one] at ht) N
  rw [e,intervalIntegral.integral_add]
  · unfold tailMoment moment
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
    · intro j hj;exact (continuous_const.mul (coord_cont.pow j)).intervalIntegrable ..
  · exact (continuous_finsetSum _ (fun j hj=>continuous_const.mul (coord_cont.pow j))).intervalIntegrable ..
  · exact (((coord_cont.pow N).continuousOn.mul (cont_kernel hx hu)).intervalIntegrable).const_mul _

#print axioms stieltjes
#print axioms finite_split
end
end AdS4CFT3.MellinMixedKKOpticalMoments
