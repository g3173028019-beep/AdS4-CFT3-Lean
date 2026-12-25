import AdS4CFT3.ThermalHairHomogeneousMetricWeight
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Actual curvature correction to the homogeneous BF radial logarithm

Let m=S/r². The genuine background speed derivative and the already
checked compact Euler drift imply m'/m=-A/r=O(r^-3). Since m→1,
m-1=O(r^-2) follows by integrating the actual derivative, and
r/S−1/r=O(r^-3). This is the geometric estimate needed for the
high-growth BF/Riccati comparison with the actual physical log scale.
It is not an assumption of an exactly AdS or bald exterior.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex MeasureTheory
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_BF_metric_weight_tail_rate (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀r≥a,
      ‖radialBFMetricWeight P r-1‖≤C/r^2∧
      ‖r/P.s r-1/r‖≤2*C/r^3:=by
  obtain ⟨D,b,Dp,bp,DB⟩:=actual_homogeneous_euler_coefficient_bound B T 0 le_rfl
  have m0:=actual_BF_metric_weight_converges B
  have upper:∀ᶠ r in atTop,radialBFMetricWeight P r<2:=
    m0.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2))
  have lower:∀ᶠ r in atTop,(1/2:ℝ)<radialBFMetricWeight P r:=
    m0.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))
  obtain ⟨c,cb⟩:=eventually_atTop.mp (upper.and lower)
  let a:=max b c
  have ap:max P.R 1<a:=bp.trans_le (le_max_left _ _)
  have derivative(r:ℝ)(hr:a≤r):
      ‖-homogeneousBFDrift P r*radialBFMetricWeight P r/r‖≤2*D/r^3:=by
    have br:b≤r:=(le_max_left _ _).trans hr
    have cr:c≤r:=(le_max_right _ _).trans hr
    have rp:0<r:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt (ap.trans_le hr))
    have mb:=cb r cr
    have mp:0<radialBFMetricWeight P r:=(by norm_num : (0:ℝ)<1/2).trans mb.2
    have e:‖homogeneousBFDrift P r‖≤D/r^2:=(DB r br 0 (by simp)).1
    rw [norm_div,norm_mul,norm_neg,Real.norm_of_nonneg mp.le,Real.norm_of_nonneg rp.le]
    calc
      _ ≤ (D/r^2)*2/r:=div_le_div_of_nonneg_right
        (mul_le_mul e mb.1.le mp.le (by positivity)) rp.le
      _ = _ :=by ring
  refine ⟨D,a,Dp,ap,?_⟩
  intro r hr
  have rp:0<r:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt (ap.trans_le hr))
  have Rle:P.R<r:=(le_max_left P.R 1).trans_lt (ap.trans_le hr)
  let f:=fun x:ℝ=>-homogeneousBFDrift P x*radialBFMetricWeight P x/x
  have cap:IntegrableOn (fun x:ℝ=>2*D/x^3) (Ioi r):=by
    have J:IntegrableOn (fun x:ℝ=>x^(-3:ℝ)) (Ioi r):=
      integrableOn_Ioi_rpow_of_lt (by norm_num) rp
    have JH:IntegrableOn (fun x:ℝ=>(2*D)*x^(-3:ℝ)) (Ioi r):=J.const_mul _
    apply JH.congr_fun _ measurableSet_Ioi
    intro x hx
    change (2*D)*x^(-3:ℝ)=2*D/x^3
    rw [Real.rpow_neg (rp.trans hx).le]
    simp only [Real.rpow_ofNat,div_eq_mul_inv,inv_pow]
  have fmeas:AEStronglyMeasurable f (volume.restrict (Ioi r)):=by
    apply (measurable_deriv (radialBFMetricWeight P)).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi r) measurableSet_Ioi] with x hx
    exact (actual_BF_metric_weight_derivative B (Rle.trans hx)).deriv
  have integrable:IntegrableOn f (Ioi r):=cap.mono' fmeas (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi r) measurableSet_Ioi] with x hx
    exact derivative x (hr.trans hx.le))
  have exactIntegral:=integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x (hx:x∈Ici r)=>actual_BF_metric_weight_derivative B (Rle.trans_le hx)) integrable m0
  have value:(∫x in Ioi r,2*D/x^3)=D/r^2:=by
    calc
      _ = ∫x in Ioi r,(2*D)*x^(-3:ℝ):=by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change 2*D/x^3=(2*D)*x^(-3:ℝ)
        rw [Real.rpow_neg (rp.trans hx).le]
        simp only [Real.rpow_ofNat,div_eq_mul_inv,inv_pow]
      _ = _ :=by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) rp]
        norm_num
        ring
  have mBound:‖radialBFMetricWeight P r-1‖≤D/r^2:=by
    rw [norm_sub_rev,←exactIntegral,←value]
    exact norm_integral_le_of_norm_le cap (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi r) measurableSet_Ioi] with x hx
      exact derivative x (hr.trans hx.le))
  refine ⟨mBound,?_⟩
  have mpl:1/2<radialBFMetricWeight P r:=(cb r ((le_max_right _ _).trans hr)).2
  have mp:0<radialBFMetricWeight P r:=(by norm_num : (0:ℝ)<1/2).trans mpl
  have sn:P.s r≠0:=(T.speed r Rle).ne'
  have e:r/P.s r-1/r=(1-radialBFMetricWeight P r)/(r*radialBFMetricWeight P r):=by
    unfold radialBFMetricWeight
    field_simp [rp.ne',sn] <;> ring
  rw [e,norm_div,Real.norm_of_nonneg (mul_nonneg rp.le mp.le),norm_sub_rev]
  calc
    _ ≤ (D/r^2)/(r*radialBFMetricWeight P r):=div_le_div_of_nonneg_right mBound (by positivity)
    _ ≤ (D/r^2)/(r*(1/2)):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left mpl.le rp.le)
    _ = _ :=by ring

#print axioms actual_BF_metric_weight_tail_rate
end AdS4CFT3.Scalar.Thermal.Homogeneous
