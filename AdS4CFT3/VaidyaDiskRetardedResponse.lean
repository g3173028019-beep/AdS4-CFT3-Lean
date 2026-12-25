import AdS4CFT3.VaidyaDiskEFMetric

/-!
# Retarded linear response from the vacuum-subtracted EF disk integral

The response is derived for bounded measurable injection on the actual
causal interval. No differentiability of the source, its turn-on, or
its switch-off is required. We differentiate the *integrated* signed
area, not just its formal integrand; sqrt is used only with a positive
radicand when the expression is identified with the spacelike area.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaDisk

def amplitudeQuotient (R z m η : ℝ) := m*z*(R^2-z^2)/(sqrt (diskRoot R z m η)+R)
def signedDiskArea (R t : ℝ) (m : ℝ→ℝ) (η : ℝ) := ∫ z in 0..R, localDifference R z (m (t-z)) η
def retardedResponse (R t : ℝ) (m : ℝ→ℝ) := ∫ z in 0..R, m (t-z)*weight R z

theorem source_needed_only_on_past {R t : ℝ} (H : 0≤R) {m n : ℝ→ℝ}
    (E : EqOn m n (Icc (t-R) t)) : retardedResponse R t m=retardedResponse R t n := by
  apply intervalIntegral.integral_congr; intro z Z
  rw [uIcc_of_le H] at Z; dsimp; rw [E (show t-z∈Icc (t-R) t from ⟨by linarith [Z.2],by linarith [Z.1]⟩)]

theorem quotient_factor (R z m η : ℝ) :
    localDifference R z m η=η*amplitudeQuotient R z m η := by unfold localDifference amplitudeQuotient; ring

theorem vacuum_quotient {R : ℝ} (P : 0<R) (z m : ℝ) :
    amplitudeQuotient R z m 0=m*weight R z := by
  simp only [amplitudeQuotient,diskRoot,zero_mul,add_zero,sqrt_sq P.le,weight]
  rw [←two_mul]; ring

theorem regular_quotient {R : ℝ} (P : 0<R) (z m : ℝ) : Continuous (amplitudeQuotient R z m) := by
  unfold amplitudeQuotient diskRoot
  have d : Continuous (fun η:ℝ=>sqrt (R^2+η*m*z^3*(R^2-z^2))+R) := by fun_prop
  exact continuous_const.div d (fun _=>ne_of_gt (add_pos_of_nonneg_of_pos (sqrt_nonneg _) P))

theorem measurable_quotient (R t η : ℝ) {m : ℝ→ℝ} (M : Measurable m) :
    Measurable (fun z=>amplitudeQuotient R z (m (t-z)) η) := by
  unfold amplitudeQuotient diskRoot; fun_prop

theorem quotient_bound {R z m B : ℝ} (P : 0<R) (Z : z∈Icc (0:ℝ) R) (M : |m|≤B) (η : ℝ) :
    |amplitudeQuotient R z m η|≤B*R^2 := by
  have zz : z^2≤R^2 := by exact sq_le_sq' (by linarith [Z.1,P]) Z.2
  have den : R≤sqrt (diskRoot R z m η)+R := by linarith [sqrt_nonneg (diskRoot R z m η)]
  have bm := (abs_nonneg m).trans M
  unfold amplitudeQuotient
  rw [abs_div,abs_of_pos (P.trans_le den),abs_mul,abs_mul,abs_of_nonneg Z.1,abs_of_nonneg (sub_nonneg.mpr zz)]
  apply (div_le_iff₀ (P.trans_le den)).mpr
  calc |m| *z*(R^2-z^2) ≤ B*R*R^2 :=
        mul_le_mul (mul_le_mul M Z.2 Z.1 bm) (sub_le_self _ (sq_nonneg z)) (sub_nonneg.mpr zz) (mul_nonneg bm P.le)
    _ = B*R^2*R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left den (mul_nonneg bm (sq_nonneg _))

theorem near_vacuum_spacelike {R z m η : ℝ} (P : 0<R) (Z : z∈Icc (0:ℝ) R)
    (SM : |η*m| *R^3<1) : 0<diskRoot R z m η := by
  have zz := sq_le_sq' (show -R≤z by linarith [Z.1]) Z.2
  have cc := pow_le_pow_left₀ Z.1 Z.2 3
  have z3 : 0≤z^3 := pow_nonneg Z.1 3
  have bound : |η*m| *z^3≤|η*m| *R^3 := mul_le_mul_of_nonneg_left cc (abs_nonneg _)
  have neg : -(|η*m| *z^3*(R^2-z^2))≤η*m*z^3*(R^2-z^2) := by
    rw [←neg_mul,←neg_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_abs_le _) z3) (sub_nonneg.mpr zz)
  have up := mul_le_mul_of_nonneg_left (sub_le_self (R^2) (sq_nonneg z)) (mul_nonneg (abs_nonneg (η*m)) z3)
  have fin := mul_lt_mul_of_pos_right (bound.trans_lt SM) (sq_pos_of_pos P)
  unfold diskRoot; linarith

theorem physical_signed_integrand {R z : ℝ} (P : 0<R) (Z : z∈Ioo (0:ℝ) R) (m : ℝ→ℝ) (η t φ : ℝ)
    (SM : |η*m (t-z)| *R^3<1) :
    efArea m η (diskEvent R t z φ) (diskInfall R z φ) (diskAngular R z φ)-R/z^2=
      localDifference R z (m (t-z)) η := by
  have pos := near_vacuum_spacelike P (show z∈Icc (0:ℝ) R from ⟨Z.1.le,Z.2.le⟩) SM
  rw [physical_disk_density Z m η t φ pos.le,rationalized_area P Z.1.ne' pos.le]

theorem integrated_vacuum_response {R : ℝ} (P : 0<R) (t : ℝ) {m : ℝ→ℝ} (M : Measurable m)
    {B : ℝ} (H : ∀v∈Icc (t-R) t, |m v|≤B) :
    HasDerivAt (signedDiskArea R t m) (retardedResponse R t m) 0 := by
  have lim : Tendsto (fun η=>∫ z in 0..R,amplitudeQuotient R z (m (t-z)) η)
      (𝓝 (0:ℝ)) (𝓝 (retardedResponse R t m)) := by
    unfold retardedResponse
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>B*R^2)
    · exact Eventually.of_forall (fun η=>(measurable_quotient R t η M).aestronglyMeasurable)
    · refine Eventually.of_forall (fun η=>Eventually.of_forall (fun z Z=>?_))
      rw [uIoc_of_le P.le] at Z
      have V : t-z∈Icc (t-R) t := ⟨by linarith [Z.2],by linarith [Z.1]⟩
      simpa only [Real.norm_eq_abs] using quotient_bound P ⟨Z.1.le,Z.2⟩ (H _ V) η
    · exact intervalIntegrable_const
    · refine Eventually.of_forall (fun z _=>?_); rw [←vacuum_quotient P]
      exact (regular_quotient P z (m (t-z))).continuousAt
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field]
  apply (lim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with η (hη : η∈({0}ᶜ : Set ℝ))
  have nz : η≠0 := hη
  simp only [signedDiskArea,quotient_factor,intervalIntegral.integral_const_mul,zero_mul,intervalIntegral.integral_zero,sub_zero]
  field_simp [nz]

#print axioms integrated_vacuum_response
end AdS4CFT3.VaidyaDisk
