import AdS4CFT3.DiskQESCovariantTwoNormalAngularUV
import AdS4CFT3.DiskQESCovariantCompactVariationAnalysis

/-! # Uniform actual UV radial current control on the full circle

The regular two-normal model has a determinant continuously
equal to one at the entire compact rim. The compact tube
lemma gives a common positive gap there. The actual
normalizable radial jets are uniformly O(t²) by their
periodic smoothness and two vanishing rim jets; the angular
jets and redshift are uniformly bounded. Explicit estimates
of the mixed term then control both full nonlinear physical
radial momenta uniformly at the true UV rim. This is the
domination needed to pass their pointwise Taylor readouts
through the genuine circular integral.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem actual_regular_covariant_uniform_rim_det_lower {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A):
    ∃δ>0,∀t∈Ioo (0:ℝ) δ,∀φ∈Icc (0:ℝ) (2*π),
      (1/2:ℝ)<regularTemporalDeterminant H P Q R A (t,φ) := by
  let V:={x:ℝ×ℝ|ang x.1≠0 ∧ (1/2:ℝ)<regularTemporalDeterminant H P Q R A x}
  have C:Continuous (fun x:ℝ×ℝ=>ang x.1):=by unfold ang;fun_prop
  have VO:IsOpen V:=by
    rw [isOpen_iff_mem_nhds]
    intro x X
    change ang x.1≠0 ∧ (1/2:ℝ)<regularTemporalDeterminant H P Q R A x at X
    have E:∀ᶠ y in 𝓝 x,ang y.1≠0:=(C.continuousAt (x:=x)).eventually_ne X.1
    have L:∀ᶠ y in 𝓝 x,(1/2:ℝ)<regularTemporalDeterminant H P Q R A y:=
      (regular_covariant_det_contDiffAt_of_ang_ne M X.1).continuousAt.eventually (lt_mem_nhds X.2)
    exact E.and L
  have Z:({0}:Set ℝ)×ˢIcc (0:ℝ) (2*π)⊆V:=by
    intro x X
    have T:x.1=0:=X.1
    have Y:0=x.1:=T.symm
    rcases x with ⟨t,φ⟩
    simp only at T;subst t
    change ang 0≠0 ∧ (1/2:ℝ)<regularTemporalDeterminant H P Q R A (0,φ)
    rw [actual_regular_covariant_rim_det_one H0 M φ]
    norm_num [ang]
  obtain ⟨U,W,U0,W0,H0,H1,L⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc VO Z
  have H:U∈𝓝 (0:ℝ):=U0.mem_nhds (H0 (mem_singleton 0))
  obtain ⟨δ,D,DU⟩:=Metric.mem_nhds_iff.mp H
  refine ⟨δ,D,?_⟩
  intro t T φ X
  have B:t∈ball (0:ℝ) δ:=by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos T.1];exact T.2
  exact (L ⟨DU B,H1 X⟩).2

theorem covariant_uv_radial_pointwise_bound {t h m p q a b : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (M0 : 0≤m) (H : redshift h≤m) (P : |p|≤m*t^2) (A : |a|≤m*t^2)
    (Q : |q|≤m) (B : |b|≤m)
    (D : (1/2:ℝ)≤determinant t h p q a b):
    |spatialConjugateMomentumR t h p q a b/t^2|≤2*(m+2*m^4) ∧
      |redshift h*temporalMatrixRadial t p q a b/(t^2*sqrt (determinant t h p q a b))|≤2*m*(m+2*m^3) := by
  have t0:0<t^2:=sq_pos_of_pos T.1
  have G:0≤redshift h:=(temporal_redshift_positive h).le
  have D0:0≤determinant t h p q a b:=(by norm_num : (0:ℝ)≤1/2).trans D
  have N:(1/2:ℝ)≤sqrt (determinant t h p q a b):=by
    apply (le_sqrt (by norm_num) D0).mpr
    linarith only [D]
  have N0:0<sqrt (determinant t h p q a b):=(by norm_num : (0:ℝ)<1/2).trans_le N
  have V:ang t≤1:=by unfold ang;linarith only [sq_nonneg t]
  have V0:0≤ang t:=(ang_pos T).le
  have P0:|p/t^2|≤m:=by rw [abs_div,abs_of_pos t0];exact (div_le_iff₀ t0).mpr P
  have A0:|a/t^2|≤m:=by rw [abs_div,abs_of_pos t0];exact (div_le_iff₀ t0).mpr A
  let w:=p/t^2*b-q*(a/t^2)
  have W:|w|≤2*m^2:=by
    have U:|p/t^2*b-q*(a/t^2)|≤|p/t^2*b|+|q*(a/t^2)|:=by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (p/t^2*b) (-(q*(a/t^2)))
    rw [abs_mul,abs_mul] at U
    have E:=mul_le_mul P0 B (abs_nonneg b) M0
    have F:=mul_le_mul Q A0 (abs_nonneg _) M0
    change |w|≤_
    nlinarith only [U,E,F]
  have S:|ang t*(p/t^2)-redshift h*b*w|≤m+2*m^4:=by
    have L:|ang t*(p/t^2)-redshift h*b*w|≤|ang t*(p/t^2)|+|redshift h*b*w|:=by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (ang t*(p/t^2)) (-(redshift h*b*w))
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg V0,abs_of_nonneg G] at L
    have E:=mul_le_mul V P0 (abs_nonneg _) zero_le_one
    have F:=mul_le_mul (mul_le_mul H B (abs_nonneg b) M0) W (abs_nonneg _) (mul_nonneg M0 M0)
    nlinarith only [L,E,F]
  have T0:|ang t*(a/t^2)-q*w|≤m+2*m^3:=by
    have L:|ang t*(a/t^2)-q*w|≤|ang t*(a/t^2)|+|q*w|:=by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (ang t*(a/t^2)) (-(q*w))
    rw [abs_mul,abs_mul,abs_of_nonneg V0] at L
    have E:=mul_le_mul V A0 (abs_nonneg _) zero_le_one
    have F:=mul_le_mul Q W (abs_nonneg _) M0
    nlinarith only [L,E,F]
  constructor
  · have E:spatialConjugateMomentumR t h p q a b/t^2=
      (ang t*(p/t^2)-redshift h*b*w)/sqrt (determinant t h p q a b):=by
      unfold spatialConjugateMomentumR minor w;ring
    rw [E,abs_div,abs_of_pos N0]
    apply (div_le_iff₀ N0).mpr
    have L:=mul_le_mul_of_nonneg_left N (show 0≤2*(m+2*m^4) by positivity)
    nlinarith only [L,S]
  · have E:redshift h*temporalMatrixRadial t p q a b/(t^2*sqrt (determinant t h p q a b))=
      redshift h*(ang t*(a/t^2)-q*w)/sqrt (determinant t h p q a b):=by
      unfold temporalMatrixRadial temporal11 temporal12 w
      field_simp [T.1.ne',N0.ne']
      <;> ring
    rw [E,abs_div,abs_mul,abs_of_nonneg G,abs_of_pos N0]
    apply (div_le_iff₀ N0).mpr
    have L:=mul_le_mul_of_nonneg_left N (show 0≤2*m*(m+2*m^3) by positivity)
    have X:=mul_le_mul H T0 (abs_nonneg _) M0
    nlinarith only [L,X]

theorem actual_regular_covariant_uv_radial_uniform_bound {h : ℝ→ℝ→ℝ}
    (H0 : PhysicalFiniteGraph h) {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ}
    (M : RegularTemporalChartModel h u H P Q R A)
    (ZP : ∀φ,compactChartPartialR P (0,φ)=0) (ZR : ∀φ,compactChartPartialR R (0,φ)=0):
    ∃δ>0,∃C≥0,∀t∈Ioo (0:ℝ) δ,∀φ∈Icc (0:ℝ) (2*π),
      |regularSpatialMomentumR H P Q R A (t,φ)|≤C ∧
      |regularTemporalMomentumR H P Q R A (t,φ)|≤C := by
  obtain ⟨p0,q0,r0,a0,_,_⟩:=actual_regular_covariant_normal_traces H0 M
  obtain ⟨p,P0,PB⟩:=regular_zero_first_jet_field_quadratic_bound (M.spatialRadialSmooth.of_le (by decide)) M.spatialRadialPeriodic p0 ZP
  obtain ⟨r,R0,RB⟩:=regular_zero_first_jet_field_quadratic_bound (M.temporalRadialSmooth.of_le (by decide)) M.temporalRadialPeriodic r0 ZR
  obtain ⟨q,Q0,QB⟩:=actual_regular_periodic_field_globally_bounded M.spatialAngularSmooth.continuous M.spatialAngularPeriodic
  obtain ⟨a,A0,AB⟩:=actual_regular_periodic_field_globally_bounded M.temporalAngularSmooth.continuous M.temporalAngularPeriodic
  obtain ⟨b,B0,HB⟩:=actual_regular_periodic_field_globally_bounded M.heightSmooth.continuous M.heightPeriodic
  obtain ⟨d,d0,DB⟩:=actual_regular_covariant_uniform_rim_det_lower H0 M
  let m:=1+p+r+q+a+(exp b)^2
  have m0:0≤m:=by unfold m;positivity
  let δ:=min d 1
  let C:=2*(m+2*m^4)+2*m*(m+2*m^3)
  refine ⟨δ,lt_min d0 zero_lt_one,C,by unfold C;positivity,?_⟩
  intro t T φ V
  have T0:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans_le (min_le_right _ _)⟩
  have T1:t∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self T0
  have D:1/2≤regularTemporalDeterminant H P Q R A (t,φ):=(DB t ⟨T.1,T.2.trans_le (min_le_left _ _)⟩ φ V).le
  have P1:|P (t,φ)|≤m*t^2:=(PB t T1 φ).trans (mul_le_mul_of_nonneg_right (by unfold m;linarith only [R0,Q0,A0,sq_nonneg (exp b)]) (sq_nonneg _))
  have R1:|R (t,φ)|≤m*t^2:=(RB t T1 φ).trans (mul_le_mul_of_nonneg_right (by unfold m;linarith only [P0,Q0,A0,sq_nonneg (exp b)]) (sq_nonneg _))
  have Q1:|Q (t,φ)|≤m:=(QB t T1 φ).trans (by unfold m;linarith only [P0,R0,A0,sq_nonneg (exp b)])
  have A1:|A (t,φ)|≤m:=(AB t T1 φ).trans (by unfold m;linarith only [P0,Q0,R0,sq_nonneg (exp b)])
  have H1:redshift (H (t,φ))≤m:=by
    have E:exp (-(H (t,φ)))≤exp b:=exp_le_exp.mpr (by linarith only [(abs_le.mp (HB t T1 φ)).1])
    have L:redshift (H (t,φ))≤(exp b)^2:=pow_le_pow_left₀ (exp_nonneg _) E 2
    exact L.trans (by unfold m;linarith only [P0,Q0,R0,A0])
  obtain ⟨X,Y⟩:=covariant_uv_radial_pointwise_bound T0 m0 H1 P1 R1 Q1 A1 D
  exact ⟨X.trans (le_add_of_nonneg_right (by positivity)),Y.trans (le_add_of_nonneg_left (by positivity))⟩

#print axioms actual_regular_covariant_uv_radial_uniform_bound
end AdS4CFT3.DiskQES.Covariant
