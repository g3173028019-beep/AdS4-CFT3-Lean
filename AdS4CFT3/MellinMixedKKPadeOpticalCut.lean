import AdS4CFT3.MellinMixedKKPadeMomentMatch
import AdS4CFT3.MellinMixedKKPhysicalChargeDensity
/-!
# Exact positive optical remainder for the cubic-data rational detector

The matched CFT predictor N(h)/D(h) is a lower bound on the physical
normalized 11D angular cut. Its error is exactly
h⁴/D(h)² times the true Stieltjes transform of the squared monic
orthogonality polynomial. This is an identity throughout 0<x<1,
not a formal power-series claim. The charge-coordinate bound
D(1−x)≥3x/4 prevents a spurious small-x divergence in physical bins.
-/
namespace AdS4CFT3.MellinMixedKKPadeOpticalCut
open Real Set MeasureTheory
open scoped Interval
open MellinMixedKKPadeMomentMatch
open MellinMixedKKOpticalMoments (kernel coord coord_cont)
open MellinMixedKKInwardJets (h)
open MellinMixedKKAllEdgeOrders (ratio)
noncomputable section

def form (h u:ℝ):ℝ:=(1+h*u-a*h)*(den h+h^2*poly u)
def variance (x:ℝ):ℝ:=∫t in (0:ℝ)..1,(poly (coord t))^2*kernel x t

theorem poly_cont:Continuous poly:=by unfold poly;fun_prop

theorem identity {x t:ℝ} (hx:0<x) (xu:x<1) (ht:t∈Set.Icc (0:ℝ) 1):
    den (h x)^2 * kernel x t = form (h x) (coord t)+h x^4*(poly (coord t)^2*kernel x t) := by
  have z:=MellinMixedKKOpticalMoments.denominator hx xu ht
  unfold kernel form den poly
  field_simp [z.ne'];ring

theorem form_integral (g:ℝ):
    (∫t in (0:ℝ)..1,form g (coord t))=den g*num g := by
  let v:List ℝ:=[(1-a*g)*(den g+g^2*b),g*(den g+g^2*b)-(1-a*g)*a*g^2,
    (1-a*g)*g^2-a*g^3,g^3]
  have F (u:ℝ):form g u=horner v u:=by simp [form,poly,v,horner];ring
  simp only [F,response_zero]
  obtain ⟨c0,c1,c2,c3,_⟩:=five
  norm_num [v,applyMom,c0,c1,c2,c3,den,num,a,b];ring

theorem den_shape (x:ℝ):den (h x)=(17*x^2+16*x+2)/35:=by unfold den h a b;ring
theorem den_positive {x:ℝ} (hx:0≤x):0<den (h x):=by rw [den_shape];positivity

theorem den_coercive (x:ℝ):(3/4)*x≤den (h x):=by
  rw [den_shape];nlinarith [sq_nonneg (136*x-41)]

theorem numerator_positive {x:ℝ} (hx:0≤x):0<num (h x):=by unfold num h;linarith

theorem weighted_integrable {x:ℝ} (hx:0<x) (xu:x<1):
  IntervalIntegrable (fun t=>poly (coord t)^2*kernel x t) volume 0 1 :=
  (((poly_cont.comp coord_cont).pow 2).continuousOn.mul
      (MellinMixedKKOpticalMoments.cont_kernel hx xu)).intervalIntegrable

theorem exact {x:ℝ} (hx:0<x) (xu:x<1):
    ratio x/(7/8)-num (h x)/den (h x)=h x^4*variance x/(den (h x))^2 := by
  have KF:=weighted_integrable hx xu
  have FI:IntervalIntegrable (fun t=>form (h x) (coord t)) volume 0 1:=by
    apply Continuous.intervalIntegrable
    unfold form poly coord;fun_prop
  have E:den (h x)^2*(∫t in (0:ℝ)..1,kernel x t)=den (h x)*num (h x)+h x^4*variance x:=by
    rw [←intervalIntegral.integral_const_mul,←form_integral]
    unfold variance
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add FI (KF.const_mul _)]
    apply intervalIntegral.integral_congr;intro t ht
    exact identity hx xu (by rwa [Set.uIcc_of_le zero_le_one] at ht)
  rw [MellinMixedKKOpticalMoments.stieltjes hx xu]
  field_simp [(den_positive hx.le).ne'];linear_combination E

theorem variance_bounds {x:ℝ} (hx:0<x) (xu:x<1):0≤variance x ∧ variance x≤(4/11025)/x := by
  have FI:IntervalIntegrable (fun t=>poly (coord t)^2) volume 0 1:=
    (((poly_cont.comp coord_cont).pow 2).intervalIntegrable ..)
  unfold variance
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one;intro t ht
    exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (MellinMixedKKPositiveEdgeData.kernel_bounds hx xu ht).1)
  · have E:=intervalIntegral.integral_mono_on (μ:=volume)
      (f:=fun t=>poly (coord t)^2*kernel x t) (g:=fun t=>poly (coord t)^2*(1/x))
      zero_le_one (weighted_integrable hx xu) (FI.mul_const _)
      (fun t ht=>mul_le_mul_of_nonneg_left (MellinMixedKKPositiveEdgeData.kernel_bounds hx xu ht).2 (sq_nonneg _))
    rw [intervalIntegral.integral_mul_const,squared_norm] at E
    exact E.trans_eq (by ring)

#print axioms exact
#print axioms variance_bounds
end
end AdS4CFT3.MellinMixedKKPadeOpticalCut
