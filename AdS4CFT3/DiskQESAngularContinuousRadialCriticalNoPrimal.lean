import AdS4CFT3.DiskQESAngularSmoothRadialPeakThreshold

/-!
# Critical nonattainment needs only a continuous interior source

The smooth-source L¹ pole used differentiability
of F at a maximizing depth, but original finite
quadratic energy already fails under the weaker
continuous-source hypothesis. The actual saturation
itself is differentiable since J'=εF. Its derivative
at the critical maximum is zero, so close to that
peak the gap is bounded by |t−a|. The squared
weighted inverse then dominates the logarithmically
nonintegrable 1/(t−a) on a right strip. Thus no
original full physical weak QES can attain a
critical source even without differentiability of F.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_radial_critical_peak_linear_gap {F : ℝ→ℝ}
    (S : PrescribedRadialAffineSource F) (eps : ℝ) {a : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a)
    (Z : radialActualSaturation eps F a=1):
    ∃w>0,a+w<1 ∧ ∀t∈Ioo a (a+w),
      0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t) ∧
      exactRadialCurrentGap t (radialAffineStateCurrent eps F t)≤t-a ∧ t-a≤1/2 := by
  let f:=radialActualSaturation eps F
  have D:HasDerivAt f 0 a:=by
    have J:HasDerivAt f (deriv f a) a:=(actual_radial_saturation_hasDerivAt S eps A).differentiableAt.hasDerivAt
    rwa [actual_radial_saturation_peak_deriv_zero S eps A M] at J
  have L:=D.tendsto_slope
  rw [slope_fun_def_field] at L
  have B:∀ᶠt in 𝓝[≠] a,dist ((f t-f a)/(t-a)) 0<1:=
    Metric.tendsto_nhds.mp L 1 zero_lt_one
  obtain ⟨b,B0,B1⟩:=Metric.mem_nhdsWithin_iff.mp B
  let w:=min b (min ((1-a)/2) (1/2))
  have W:0<w:=lt_min B0 (lt_min (by linarith only [A.2]) (by norm_num))
  have W0:w≤b:=min_le_left _ _
  have W1:w≤(1-a)/2:=(min_le_right _ _).trans (min_le_left _ _)
  have W2:w≤1/2:=(min_le_right _ _).trans (min_le_right _ _)
  have U:a+w<1:=by linarith only [W1,A.2]
  refine ⟨w,W,U,?_⟩
  intro t T
  have P:0<t-a:=sub_pos.mpr T.1
  have X:t∈Ioo (0:ℝ) 1:=⟨A.1.trans T.1,T.2.trans U⟩
  have H:dist t a<b:=by
    rw [Real.dist_eq,abs_of_pos P]
    linarith only [T.2,W0]
  have Q:=B1 ⟨H,ne_of_gt T.1⟩
  change dist ((f t-f a)/(t-a)) 0<1 at Q
  rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos P] at Q
  have R:|f t-f a|<t-a:=by
    have N:|f t-f a|<1*(t-a):=(div_lt_iff₀ P).mp Q
    simpa only [one_mul] using N
  have Z0:f a=1:=Z
  have F0:f t≤f a:=M (Ioo_subset_Icc_self X)
  rw [Z0] at R F0
  change 0≤1-f t ∧ 1-f t≤t-a ∧ t-a≤1/2
  exact ⟨sub_nonneg.mpr F0,by linarith only [neg_abs_le (f t-1),R],by linarith only [T.2,W2]⟩

theorem actual_radial_inverse_squared_simple_pole {F : ℝ→ℝ} {eps a t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (A : a<t)
    (G : 0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t))
    (G1 : exactRadialCurrentGap t (radialAffineStateCurrent eps F t)≤t-a)
    (G2 : t-a≤1/2):
    (1/2)/(t-a)≤(actualRadialInverseWeighted eps F t)^2 := by
  let g:=exactRadialCurrentGap t (radialAffineStateCurrent eps F t)
  have S:1/2≤radialActualSaturation eps F t:=by
    change 1-radialActualSaturation eps F t≤t-a at G1
    linarith only [G1,G2]
  have P:0<t^2*g:=mul_pos (sq_pos_of_pos T.1) G
  have Q:t^2*g≤t-a:=by
    have W:t^2≤1:=pow_le_one₀ T.1.le T.2.le
    exact (by simpa using mul_le_mul_of_nonneg_right W G.le : t^2*g≤g).trans G1
  rw [actual_radial_inverse_weighted_square T G]
  apply (div_le_div_iff₀ (sub_pos.mpr A) P).mpr
  exact (mul_le_mul_of_nonneg_left Q (by norm_num : (0:ℝ)≤1/2)).trans
    (mul_le_mul_of_nonneg_right S (sub_nonneg.mpr A.le))

theorem actual_continuous_radial_critical_inverse_not_L2_of_ae_gap {F : ℝ→ℝ}
    (S : PrescribedRadialAffineSource F) (eps : ℝ) {a : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a)
    (Z : radialActualSaturation eps F a=1)
    (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap (generalRadialNaturalCurrent S eps) x):
    ¬PhysicalDualInverseIntegrable (generalRadialNaturalCurrent S eps) := by
  intro I
  obtain ⟨w,W,W1,L⟩:=actual_radial_critical_peak_linear_gap S eps A M Z
  have T0:Ioo a (a+w)⊆Ioo (0:ℝ) 1:=fun _ T=>⟨A.1.trans T.1,T.2.trans W1⟩
  have G0:∀ᵐt ∂volume.restrict (Ioo a (a+w)),0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t):=
    (general_radial_positive_gap_ae_depth S eps G).filter_mono (ae_mono (Measure.restrict_mono T0 le_rfl))
  have J:= (actual_radial_inverse_L2_implies_one_dimensional_square S eps I).mono_set T0
  have H:IntegrableOn (fun t:ℝ=>(1/2)/(t-a)) (Ioo a (a+w)) volume:=by
    apply J.mono'
    · exact (show Measurable (fun t:ℝ=>(1/2)/(t-a)) by fun_prop).aestronglyMeasurable
    · filter_upwards [G0,ae_restrict_mem measurableSet_Ioo] with t GT T
      rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr T.1.le))]
      exact actual_radial_inverse_squared_simple_pole (T0 T) T.1 GT (L t T).2.1 (L t T).2.2
  exact actual_shifted_simple_pole_not_integrable W (by norm_num : (0:ℝ)<1/2) H

theorem actual_continuous_radial_critical_no_primal {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps a : ℝ} (E : 0<eps)
    (A : a∈Ioo (0:ℝ) 1)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a)
    (Z : radialActualSaturation eps F a=1):
    ¬∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u (generalRadialDiskForce S) eps=0 := by
  rintro ⟨u,U⟩
  let F0:=generalRadialDiskForce S
  let j:=generalRadialNaturalCurrent S eps
  let k:=exactWeakAreaForceVector u.1
  have G:∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t):=by
    intro t T
    change 0≤1-radialActualSaturation eps F t
    exact sub_nonneg.mpr ((M (Ioo_subset_Icc_self T)).trans_eq Z)
  have J:=general_radial_current_certificate H P S eps G
  have M0:=actual_general_radial_nonsupercritical_dual_optimal H P S E G
  obtain ⟨K,_,M1⟩:=actual_exact_affine_qes_dual_attainment H P F0 E u U
  have Q:j=k:=actual_affine_dual_minimum_unique H P F0 eps J K M0 M1
  have G0:∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x:=by rw [Q];exact actual_weak_area_force_gap_positive_ae u.1
  have I:PhysicalDualInverseIntegrable k:=actual_weak_area_force_inverse_integrable u.1
  rw [←Q] at I
  exact actual_continuous_radial_critical_inverse_not_L2_of_ae_gap S eps A M Z G0 I

#print axioms actual_continuous_radial_critical_no_primal
end AdS4CFT3.DiskQES.Angular
