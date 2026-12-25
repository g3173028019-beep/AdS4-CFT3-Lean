import AdS4CFT3.DiskQESAngularSmoothRadialPeakQuadraticGap
import AdS4CFT3.DiskQESAngularCriticalConstantRadialInfiniteArea

/-!
# General smooth radial critical input has divergent inverse variation

Any actual prescribed radial L² source with a
differentiable saturation peak at depth a and
critical maximum one has a quadratic gap upper
bound. If the gap is positive AE, the true weighted
inverse on a right strip has a positive 1/(t−a)
pole lower bound, and hence cannot be L¹. This
excludes the two possible forms of critical primal
attainment: positive-measure saturation is already
impossible for a normalized actual gradient, while
AE positive gap produces this nonintegrable pole.
No assumption of nondegenerate maxima is needed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_full_circle_measure_nonzero : fullCircleVolume≠0 := by
  intro H
  have M:=full_circle_real_mass
  rw [H] at M
  simp [Measure.real] at M

theorem general_radial_positive_gap_ae_depth {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ)
    (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap (generalRadialNaturalCurrent S eps) x):
    ∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t) := by
  have K:∀ᵐx ∂diskMeasure,0<exactRadialCurrentGap x.1 (radialAffineStateCurrent eps F x.1):=by
    filter_upwards [G,general_radial_natural_current_gap S eps] with x X R
    rwa [←R]
  have B:=Measure.ae_ae_of_ae_prod K
  letI : (ae (volume.restrict (Ioc (0:ℝ) (2*π)))).NeBot:=ae_neBot.mpr actual_full_circle_measure_nonzero
  filter_upwards [B] with t T
  obtain ⟨φ,C⟩:=T.exists
  exact C

theorem actual_shifted_simple_pole_not_integrable {a w c : ℝ} (W : 0<w) (C : 0<c):
    ¬IntegrableOn (fun t:ℝ=>c/(t-a)) (Ioo a (a+w)) volume := by
  intro H
  have HI:IntervalIntegrable (fun t=>c/(t-a)) volume a (a+w):=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith only [W])).mpr H
  have K:=HI.comp_add_right a
  have KI:IntervalIntegrable (fun x:ℝ=>c/x) volume 0 w:=by
    simpa only [add_sub_cancel_right,add_sub_cancel_left,sub_self] using K
  have KU:IntervalIntegrable (fun x:ℝ=>c⁻¹*(c/x)) volume 0 w:=KI.const_mul _
  have U:IntervalIntegrable (fun x:ℝ=>x⁻¹) volume 0 w:=by
    have Q:(fun x:ℝ=>c⁻¹*(c/x))=(fun x:ℝ=>x⁻¹):=by
      funext x
      rw [div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ C.ne',one_mul]
    rwa [Q] at KU
  have V:IntegrableOn (fun x:ℝ=>x⁻¹) (Ioo (0:ℝ) w) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le W.le).mp U
  have V0:IntegrableOn (fun x:ℝ=>x^(-1:ℝ)) (Ioo (0:ℝ) w) volume:=by
    apply V.congr_fun _ measurableSet_Ioo
    intro x X
    change x⁻¹=x^(-1:ℝ)
    rw [rpow_neg X.1.le,rpow_one]
  have Impossible:= (intervalIntegral.integrableOn_Ioo_rpow_iff W).mp V0
  norm_num at Impossible

theorem actual_radial_inverse_abs_pole_from_quadratic_gap {F : ℝ→ℝ} {eps a t K : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (A : a<t) (K0 : 0<K)
    (G : 0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t))
    (G1 : exactRadialCurrentGap t (radialAffineStateCurrent eps F t)≤1/2)
    (G2 : exactRadialCurrentGap t (radialAffineStateCurrent eps F t)≤K*(t-a)^2):
    sqrt (1/(2*K))/(t-a)≤|actualRadialInverseWeighted eps F t| := by
  have C:0<1/(2*K):=div_pos zero_lt_one (mul_pos (by norm_num) K0)
  have P:0<t-a:=sub_pos.mpr A
  apply (sq_le_sq₀ (div_nonneg (sqrt_nonneg _) P.le) (abs_nonneg _)).mp
  rw [div_pow,sq_sqrt C.le,sq_abs,actual_radial_inverse_weighted_square T G]
  let g:=exactRadialCurrentGap t (radialAffineStateCurrent eps F t)
  change (1/(2*K))/(t-a)^2≤radialActualSaturation eps F t/(t^2*g)
  have G0:0<g:=G
  have S:1/2≤radialActualSaturation eps F t:=by
    change 1-radialActualSaturation eps F t≤1/2 at G1
    linarith only [G1]
  have D:t^2*g≤K*(t-a)^2:=by
    have V:t^2≤1:=pow_le_one₀ T.1.le T.2.le
    exact (by simpa using mul_le_mul_of_nonneg_right V G0.le : t^2*g≤g).trans G2
  have Y:0<t^2*g:=mul_pos (sq_pos_of_pos T.1) G0
  apply (div_le_div_iff₀ (sq_pos_of_pos P) Y).mpr
  have L:=mul_le_mul_of_nonneg_left D C.le
  have Q:1/(2*K)*(K*(t-a)^2)=(1/2)*(t-a)^2:=by field_simp [K0.ne'] <;>ring
  rw [Q] at L
  exact L.trans (mul_le_mul_of_nonneg_right S (sq_nonneg _))

theorem actual_smooth_critical_radial_inverse_not_L1_of_ae_gap {F : ℝ→ℝ}
    (S : PrescribedRadialAffineSource F) (eps : ℝ) {a : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (D : DifferentiableAt ℝ F a)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a)
    (Z : radialActualSaturation eps F a=1)
    (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap (generalRadialNaturalCurrent S eps) x):
    ¬Integrable (actualDualInverseComponent (generalRadialNaturalCurrent S eps) 0) diskMeasure := by
  intro I
  obtain ⟨b,B,B1,K,K0,L⟩:=actual_radial_smooth_critical_peak_gap_bound S eps A D M Z
  let w:=min b (1/(2*(1+K)))
  have W:0<w:=lt_min B (div_pos zero_lt_one (by positivity))
  have WB:w≤b:=min_le_left _ _
  have WB0:a+w≤a+b:=by linarith only [WB]
  have E:0<sqrt (1/(2*K)):=sqrt_pos.mpr (div_pos zero_lt_one (by positivity))
  let c:=sqrt (1/(2*K))
  have T0:Ioo a (a+w)⊆Ioo (0:ℝ) 1:=by
    intro t T
    exact ⟨A.1.trans T.1, (T.2.trans_le WB0).trans B1⟩
  have G0:=general_radial_positive_gap_ae_depth S eps G
  have G1:∀ᵐt ∂volume.restrict (Ioo a (a+w)),0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t):=
    G0.filter_mono (ae_mono (Measure.restrict_mono T0 le_rfl))
  have I0:Integrable (fun x=>actualRadialInverseWeighted eps F x.1) diskMeasure:=
    I.congr (general_radial_inverse_weighted_representative S eps)
  have I1:IntegrableOn (actualRadialInverseWeighted eps F) (Ioo (0:ℝ) 1) volume:=
    (Integrable.comp_fst_iff actual_full_circle_measure_nonzero).mp I0
  have I2:IntegrableOn (fun t=>|actualRadialInverseWeighted eps F t|) (Ioo (0:ℝ) 1) volume:=I1.abs
  have I3:IntegrableOn (fun t=>|actualRadialInverseWeighted eps F t|) (Ioo a (a+w)) volume:=I2.mono_set T0
  have H:IntegrableOn (fun t=>c/(t-a)) (Ioo a (a+w)) volume:=by
    apply I3.mono'
    · exact (show Measurable (fun t:ℝ=>c/(t-a)) by fun_prop).aestronglyMeasurable
    · filter_upwards [G1,ae_restrict_mem measurableSet_Ioo] with t GT T
      have BT:t∈Ioo a (a+b):=⟨T.1,T.2.trans_le WB0⟩
      have V:=L t BT
      have Y:0<t-a:=sub_pos.mpr T.1
      have Y1:t-a≤1/(2*(1+K)):=by
        have W0:w≤1/(2*(1+K)):=min_le_right _ _
        linarith only [T.2,W0]
      have Y2:t-a≤1/2:=Y1.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [K0]))
      have R:K*(t-a)^2≤1/2:=by
        have A0:K*(t-a)≤1/2:=by
          have Y0:K*(t-a)≤K*(1/(2*(1+K))):=mul_le_mul_of_nonneg_left Y1 K0.le
          have Z0:K*(1/(2*(1+K)))≤1/2:=by
            rw [mul_one_div]
            exact (div_le_iff₀ (by positivity)).mpr (by linarith)
          exact Y0.trans Z0
        have Q:(t-a)^2≤t-a:=by nlinarith only [mul_nonneg Y.le (show 0≤1-(t-a) by linarith only [Y2])]
        exact (mul_le_mul_of_nonneg_left Q K0.le).trans A0
      rw [Real.norm_of_nonneg (div_nonneg E.le Y.le)]
      exact actual_radial_inverse_abs_pole_from_quadratic_gap (T0 T) T.1 K0 GT (V.2.trans R) V.2
  exact actual_shifted_simple_pole_not_integrable W E H

#print axioms actual_smooth_critical_radial_inverse_not_L1_of_ae_gap
end AdS4CFT3.DiskQES.Angular
