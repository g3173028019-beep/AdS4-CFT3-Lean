import AdS4CFT3.DiskQESCovariantConeDirichlet

/-!
# The polar disk axis cannot hide a point source for the cone solution

A solution only on the punctured parameter disk might still carry
delta-function transverse area at its axis. Here the actual kernel
collapses to the mean of the inverse-radius cut, independent of the
polar angle, and its weighted radial current tends uniformly to zero.
Consequently a bounded variation has zero axis boundary pairing,
without imposing an auxiliary axial Dirichlet condition.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel
open AdS4CFT3.DiskQES.Covariant

theorem axis_mean (b : ℝ→ℝ) (φ : ℝ) :
    extension b 1 φ=(∫y in -π..π,b y)/(2*π) := by
  unfold extension average; simp [bulk,denom,lat]

theorem uniform_mean_bound {F b : ℝ→ℝ} {m : ℝ} (H : ∀φ,|F φ*b φ|≤m) :
    |(∫y in -π..π,F y*b y)/(2*π)|≤m := by
  have k : 0<2*π := by positivity
  have Q:=intervalIntegral.norm_integral_le_of_norm_le_const (a:= -π) (b:=π)
    (f:=fun y=>F y*b y) (C:=m) (fun y _=>by rw [Real.norm_eq_abs]; exact H y)
  rw [Real.norm_eq_abs,sub_neg_eq_add,←two_mul,abs_of_pos k] at Q
  rw [abs_div,abs_of_pos k,div_le_iff₀ k]; exact Q

theorem cap_current_bound {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (cap : lat t≤1/2) (φ : ℝ) :
    |radial t φ|≤28*lat t := by
  let a:=lat t; let d:=denom t φ; let c:=cos φ
  have A : 0<a := (lat_data T).1
  have D : 1/2≤d := by
    change 1/2≤1-a*c; have F:=mul_le_of_le_one_right A.le (cos_le_one φ); linarith only [F,cap]
  have p : 0<d := (by norm_num : (0:ℝ)<1/2).trans_le D
  have d2 : 1/4≤d^2 := by nlinarith only [sq_nonneg (d-1/2),D]
  have d3 : 1/8≤d^3 := by nlinarith only [mul_le_mul D d2 (by norm_num: (0:ℝ)≤1/4) p.le]
  have aa : a^2≤a := by nlinarith only [mul_nonneg A.le (sub_nonneg.mpr (lat_data T).2.1.le)]
  have tt : t^2≤1 := by nlinarith only [(lat_data T).2.2,sq_nonneg a]
  have L : |3*a^2/d^2|≤12*a := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (sq_pos_of_pos p)]
    nlinarith only [mul_le_mul_of_nonneg_left d2 A.le,aa]
  have R : |2*t^2*a*c/d^3|≤16*a := by
    rw [abs_div,abs_of_pos (pow_pos p 3),abs_mul,abs_of_nonneg (show 0≤2*t^2*a by positivity),div_le_iff₀ (pow_pos p 3)]
    have w:=mul_le_of_le_one_right (show 0≤2*t^2*a by positivity) (abs_cos_le_one φ)
    nlinarith only [w,mul_le_mul_of_nonneg_left d3 A.le,mul_le_mul_of_nonneg_right tt A.le]
  change |3*a^2/d^2-2*t^2*a*c/d^3|≤28*a
  exact (abs_sub _ _).trans (by linarith only [L,R])

theorem axis_current_uniform {b : ℝ→ℝ} (B : Continuous b) {M : ℝ} (m : 0≤M)
    (bound : ∀φ,|b φ|≤M) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (cap : lat t≤1/2) (φ : ℝ) :
    |radialCurrent (extension b) φ t|≤28*lat t*M := by
  rw [(extension_currents B T φ).1]; unfold average
  apply uniform_mean_bound (F:=fun y=>radial t (φ-y)) (b:=b)
  intro y; rw [abs_mul]
  exact mul_le_mul (cap_current_bound T cap (φ-y)) (bound y) (abs_nonneg _) (by have A:=(lat_data T).1; positivity)

theorem cap_eventually : ∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (0:ℝ) 1 ∧ lat t≤1/2 := by
  have h : lat 1=0 := by simp [lat]
  have E:=lat_cont.continuousAt.eventually_lt continuousAt_const (show lat 1<1/2 by rw [h]; norm_num)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,E.filter_mono nhdsWithin_le_nhds] with t T V using ⟨T,V.le⟩

theorem axis_pairing {b η : ℝ→ℝ} (B : Continuous b) {M N : ℝ} (m : 0≤M) (n : 0≤N)
    (bound : ∀φ,|b φ|≤M) (variation : ∀φ,|η φ|≤N) :
    Tendsto (fun t=>(∫φ in -π..π,radialCurrent (extension b) φ t*η φ)/(2*π)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have h : lat 1=0 := by simp [lat]
  have L:=((lat_cont.continuousAt.continuousWithinAt.tendsto (x:=1) (s:=Iio (1:ℝ))).const_mul 28).mul_const M
  have V:=L.mul_const N
  rw [h,mul_zero,zero_mul,zero_mul] at V
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ V
  filter_upwards [cap_eventually] with t T
  apply uniform_mean_bound (F:=fun φ=>radialCurrent (extension b) φ t) (b:=η)
  intro φ; rw [abs_mul]
  exact mul_le_mul (axis_current_uniform B m bound T.1 T.2 φ) (variation φ) (abs_nonneg _) (by have A:=(lat_data T.1).1; positivity)

#print axioms axis_mean
#print axioms axis_pairing
end AdS4CFT3.DiskQES.ConeKernel
