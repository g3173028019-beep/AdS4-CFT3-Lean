import AdS4CFT3.DiskQESAngularRadialSaturationDerivatives

/-!
# Generic smooth critical radial peak yields a local quadratic gap bound

At a genuine interior saturation maximum, the derivative
of the actual saturation vanishes. Differentiability of
the prescribed source at that point makes the first
derivative differentiable there. The definition of its
derivative therefore gives |f'(x)|≤K|x−a| near the peak.
The actual mean value theorem yields
  0≤1−f(t)≤K(t−a)^2
on a right interior strip. This is enough to detect
the critical inverse singularity, even without knowing
the precise location or shape of the maximum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_radial_saturation_peak_deriv_zero {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) {a : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a):
    deriv (radialActualSaturation eps F) a=0 := by
  have L:IsLocalMax (radialActualSaturation eps F) a:=
    M.isLocalMax (mem_of_superset (Ioo_mem_nhds A.1 A.2) Ioo_subset_Icc_self)
  exact L.deriv_eq_zero

theorem actual_radial_smooth_peak_local_derivative_bound {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (D : DifferentiableAt ℝ F a)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a):
    ∃b>0,∃K>0,∀x∈Ioo a (a+b),|deriv (radialActualSaturation eps F) x|≤K*(x-a) := by
  let f:=radialActualSaturation eps F
  let d:=deriv (deriv f) a
  let K:=|d|+1
  have K0:0<K:=by positivity
  have Z:deriv f a=0:=actual_radial_saturation_peak_deriv_zero S eps A M
  have J:= (actual_radial_saturation_derivative_differentiable_at_smooth_source S eps A D).hasDerivAt
  have L:=J.tendsto_slope
  rw [slope_fun_def_field] at L
  have B:∀ᶠx in 𝓝[≠] a,dist ((deriv f x-deriv f a)/(x-a)) d<1:=
    Metric.tendsto_nhds.mp L 1 zero_lt_one
  obtain ⟨b,B0,B1⟩:=Metric.mem_nhdsWithin_iff.mp B
  refine ⟨b,B0,K,K0,?_⟩
  intro x X
  have P:x-a>0:=sub_pos.mpr X.1
  have T:dist x a<b:=by rw [Real.dist_eq,abs_of_pos P];linarith only [X.2]
  have H:=B1 ⟨T,ne_of_gt X.1⟩
  change dist ((deriv f x-deriv f a)/(x-a)) d<1 at H
  rw [Z,sub_zero,Real.dist_eq] at H
  have W:|deriv f x/(x-a)|≤K:=by
    have S0:=abs_add_le (deriv f x/(x-a)-d) d
    rw [sub_add_cancel] at S0
    unfold K
    linarith only [H,S0]
  rw [abs_div,abs_of_pos P] at W
  exact (div_le_iff₀ P).mp W

theorem actual_radial_smooth_critical_peak_gap_bound {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (D : DifferentiableAt ℝ F a)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a)
    (Z : radialActualSaturation eps F a=1):
    ∃b>0,a+b<1 ∧ ∃K>0,∀t∈Ioo a (a+b),
      0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t) ∧
        exactRadialCurrentGap t (radialAffineStateCurrent eps F t)≤K*(t-a)^2 := by
  let f:=radialActualSaturation eps F
  obtain ⟨b,B,K,K0,L⟩:=actual_radial_smooth_peak_local_derivative_bound S eps A D M
  let w:=min b ((1-a)/2)
  have W:0<w:=lt_min B (by linarith only [A.2])
  have U:a+w<1:=by
    have R:w≤(1-a)/2:=min_le_right _ _
    linarith only [R,A.2]
  refine ⟨w,W,U,K,K0,?_⟩
  intro t T
  have C:t∈Ioo (0:ℝ) 1:=⟨A.1.trans T.1,T.2.trans U⟩
  have H:ContinuousOn f (Icc a t):=(radial_actual_saturation_continuousOn S eps).mono
    (Icc_subset_Icc A.1.le C.2.le)
  have G:DifferentiableOn ℝ f (Ioo a t):=
    fun x X=>(actual_radial_saturation_hasDerivAt S eps ⟨A.1.trans X.1,X.2.trans C.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨v,V,R⟩:=exists_deriv_eq_slope f T.1 H G
  have W0:a+w≤a+b:=by linarith only [show w≤b from min_le_left _ _]
  have V0:v∈Ioo a (a+b):=⟨V.1,(V.2.trans T.2).trans_le W0⟩
  have Q:=L v V0
  change |deriv f v|≤K*(v-a) at Q
  rw [R,abs_div,abs_of_pos (sub_pos.mpr T.1)] at Q
  have Q0:|f t-f a|≤(K*(v-a))*(t-a):=(div_le_iff₀ (sub_pos.mpr T.1)).mp Q
  have Q1:|f t-f a|≤K*(t-a)^2:=by
    have P:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right V.2.le a) K0.le) (sub_nonneg.mpr T.1.le)
    nlinarith only [P,Q0]
  have S0:f t≤f a:=M (Ioo_subset_Icc_self C)
  have Z0:f a=1:=Z
  rw [Z0] at S0 Q1
  change 0≤1-f t ∧ 1-f t≤K*(t-a)^2
  exact ⟨sub_nonneg.mpr S0,by linarith only [Q1,neg_abs_le (f t-1)]⟩

#print axioms actual_radial_smooth_critical_peak_gap_bound
end AdS4CFT3.DiskQES.Angular
