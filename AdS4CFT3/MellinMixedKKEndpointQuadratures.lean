import AdS4CFT3.MellinMixedKKPadeOpticalCut
/-!
# Two endpoint-constrained rational quadratures from five charge-edge data

Use the two positive auxiliary weights (u−1/2) and (1−u) against the
actual 11D angle measure on u=(1+t²)/2. Their first four moments use
only c₀ through c₄. Each yields a two-node Gaussian lower estimate of
its *own unnormalized* Stieltjes transform. Converting back to the
physical cut reverses the order for the upper-endpoint measure.
Consequently the two rational functions bracket the optical cut
on its whole physical domain with no unseen fifth moment in the bound.
-/
namespace AdS4CFT3.MellinMixedKKEndpointQuadratures
open Real Set MeasureTheory
open scoped Interval
open MellinMixedKKOpticalMoments (coord coord_cont kernel)
open MellinMixedKKInwardJets (h)
open MellinMixedKKAllEdgeOrders (ratio)
open MellinMixedKKPadeMomentMatch (horner applyMom response response_zero five)
noncomputable section

inductive End where | lower | upper deriving DecidableEq

def c₀:End→ℝ|.lower=> -1/2|.upper=>1
def c₁:End→ℝ|.lower=>1|.upper=> -1
def A:End→ℝ|.lower=>14/9|.upper=>4/3
def B:End→ℝ|.lower=>37/63|.upper=>3/7
def m₀:End→ℝ|.lower=>1/6|.upper=>1/3
def m₁:End→ℝ|.lower=>2/15|.upper=>1/5

def weight (s:End) (u:ℝ):ℝ:=c₀ s+c₁ s*u
def poly (s:End) (u:ℝ):ℝ:=u^2-A s*u+B s
def den (s:End) (h:ℝ):ℝ:=1-A s*h+B s*h^2
def num (s:End) (h:ℝ):ℝ:=m₀ s+(m₁ s-A s*m₀ s)*h
def integral (s:End) (x:ℝ):ℝ:=∫t in (0:ℝ)..1,weight s (coord t)*kernel x t
def variance (s:End) (x:ℝ):ℝ:=∫t in (0:ℝ)..1,
    weight s (coord t)*poly s (coord t)^2*kernel x t

theorem weight_nonnegative (s:End) {t:ℝ} (ht:t∈Set.Icc (0:ℝ) 1):0≤weight s (coord t):=by
  obtain ⟨lo,hi⟩:=MellinMixedKKOpticalMoments.range_coord ht
  cases s <;> simp [weight,c₀,c₁] <;> linarith

theorem den_physical (s:End) {x:ℝ} (xp:0≤x):0<den s (h x) := by
  cases s
  · have E:den .lower (h x)=(37*x^2+24*x+2)/63:=by unfold den h A B;ring
    rw [E];positivity
  · have E:den .upper (h x)=(9*x^2+10*x+2)/21:=by unfold den h A B;ring
    rw [E];positivity

theorem weight_cont (s:End):Continuous (fun t=>weight s (coord t)) := by
  unfold weight;exact continuous_const.add (continuous_const.mul coord_cont)

theorem integral_ok (s:End) {x:ℝ} (hx:0<x) (xu:x<1):
    IntervalIntegrable (fun t=>weight s (coord t)*kernel x t) volume 0 1 :=
  ((weight_cont s).continuousOn.mul (MellinMixedKKOpticalMoments.cont_kernel hx xu)).intervalIntegrable

theorem weighted_poly (s:End) (v:List ℝ):
    (∫t in (0:ℝ)..1,weight s (coord t)*horner v (coord t))=c₀ s*applyMom 0 v+c₁ s*applyMom 1 v := by
  let g:=fun t=>horner v (coord t)
  have G:Continuous g:=(MellinMixedKKPadeMomentMatch.horner_cont v).comp coord_cont
  have e:(∫t in (0:ℝ)..1,weight s (coord t)*g t)=
      ∫t in (0:ℝ)..1,c₀ s*g t+c₁ s*(coord t*g t):=by
    apply intervalIntegral.integral_congr;intro t _;unfold weight;ring
  change (∫t in (0:ℝ)..1,weight s (coord t)*g t)=_
  have I:IntervalIntegrable (fun t=>coord t*g t) volume 0 1:=(coord_cont.mul G).intervalIntegrable ..
  rw [e,intervalIntegral.integral_add ((G.intervalIntegrable ..).const_mul (c₀ s))
    (I.const_mul (c₁ s)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  unfold g
  rw [response_zero]
  have E:=response v 1;simp only [pow_one] at E;rw [E]

def form (s:End) (g u:ℝ):ℝ:=(1+g*u-A s*g)*(den s g+g^2*poly s u)

theorem weighted_orthogonal (s:End) :
    (∫t in (0:ℝ)..1,weight s (coord t)*poly s (coord t))=0 ∧
    (∫t in (0:ℝ)..1,weight s (coord t)*(coord t*poly s (coord t)))=0 := by
  have f (u:ℝ):poly s u=horner [B s,-A s,1] u:=by simp only [poly,horner];ring
  have g (u:ℝ):u*poly s u=horner [0,B s,-A s,1] u:=by simp only [poly,horner];ring
  obtain ⟨t0,t1,t2,t3,t4⟩:=five
  constructor
  · simp only [f,weighted_poly]
    cases s <;> norm_num [applyMom,c₀,c₁,A,B,t0,t1,t2,t3,t4]
  · simp only [g,weighted_poly]
    cases s <;> norm_num [applyMom,c₀,c₁,A,B,t0,t1,t2,t3,t4]

theorem form_expectation (s:End) (g:ℝ):
    (∫t in (0:ℝ)..1,weight s (coord t)*form s g (coord t))=den s g*num s g := by
  let v:List ℝ:=[(1-A s*g)*(den s g+g^2*B s),g*(den s g+g^2*B s)-(1-A s*g)*A s*g^2,
    (1-A s*g)*g^2-A s*g^3,g^3]
  have E (u:ℝ):form s g u=horner v u:=by simp [form,poly,horner,v];ring
  simp only [E,weighted_poly]
  obtain ⟨t0,t1,t2,t3,t4⟩:=five
  cases s <;> norm_num [v,applyMom,c₀,c₁,A,B,num,den,m₀,m₁,t0,t1,t2,t3,t4] <;> ring

theorem transform_error (s:End) {x:ℝ} (hx:0<x) (xu:x<1) :
  integral s x-num s (h x)/den s (h x)=h x^4*variance s x/den s (h x)^2 := by
  have K:=MellinMixedKKOpticalMoments.cont_kernel hx xu
  have C:Continuous (fun t=>poly s (coord t)):=by unfold poly coord;fun_prop
  have FV:IntervalIntegrable (fun t=>weight s (coord t)*poly s (coord t)^2*kernel x t) volume 0 1:=
    (((weight_cont s).mul (C.pow 2)).continuousOn.mul K).intervalIntegrable
  have FI:IntervalIntegrable (fun t=>weight s (coord t)*form s (h x) (coord t)) volume 0 1:=by
    apply Continuous.intervalIntegrable
    unfold weight form poly coord;fun_prop
  have E:den s (h x)^2*integral s x=den s (h x)*num s (h x)+h x^4*variance s x:=by
    unfold integral variance
    rw [←form_expectation,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add FI (FV.const_mul _)]
    apply intervalIntegral.integral_congr;intro t ht
    have n:=MellinMixedKKOpticalMoments.denominator hx xu (by rwa [Set.uIcc_of_le zero_le_one] at ht)
    unfold form den poly kernel
    field_simp [n.ne'];ring
  field_simp [(den_physical s hx.le).ne'];linear_combination E

theorem gaussian_lower (s:End) {x:ℝ} (hx:0<x) (xu:x<1):
    num s (h x)/den s (h x) ≤ integral s x := by
  have v:0≤variance s x := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    exact mul_nonneg (mul_nonneg (weight_nonnegative s ht) (sq_nonneg _))
      (zero_le_one.trans (MellinMixedKKPositiveEdgeData.kernel_bounds hx xu ht).1)
  apply sub_nonneg.mp;rw [transform_error s hx xu];positivity

#print axioms transform_error
#print axioms gaussian_lower
end
end AdS4CFT3.MellinMixedKKEndpointQuadratures
