import AdS4CFT3.DiskBlackBraneHorizonFromPairData

/-!
# Certified interval inversion of measured tip heights and curvatures

The preceding inverse is algebraic, hence the observed error rectangle
admits exact extremal mass bounds. In the physical box 0≤2TK≤1 the
mass strictly decreases with T and is affine decreasing in K. The
following finite bound needs no Taylor expansion or unquantified error.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem curvatureMass_height_order {a b K : ℝ} (ap : 0<a) (ab : a≤b) (k : 0≤K) (valid : 2*b*K≤1) :
    curvatureMass b K≤curvatureMass a K := by
  have bp := ap.trans_le ab
  have num : 1-2*b*K≤1-2*a*K := by nlinarith only [mul_le_mul_of_nonneg_right ab k]
  have den := pow_le_pow_left₀ ap.le ab 3
  unfold curvatureMass
  exact div_le_div₀ (by linarith only [num,valid]) num (pow_pos ap 3) den

theorem curvatureMass_curvature_error {T K δ : ℝ} (hp : 0<T) :
    curvatureMass T (K+δ)-curvatureMass T K= -2*δ/T^2 := by
  unfold curvatureMass
  field_simp [hp.ne']; ring

theorem curvatureMass_curvature_order {T a b : ℝ} (hp : 0<T) (ab : a≤b) :
    curvatureMass T b≤curvatureMass T a := by
  unfold curvatureMass
  exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left ab hp.le]) (pow_nonneg hp.le _)

theorem certified_mass_interval {M r R K t₀ t₁ k₀ k₁ : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R)
    (data : Filter.Tendsto (fun d=>(capDepth M r-actualContactDepth M r R d)/(d-tipRadiusThreshold M r R)^2)
      (nhdsWithin (tipRadiusThreshold M r R) {tipRadiusThreshold M r R}ᶜ) (nhds K))
    (Tbox : capDepth M r∈Icc t₀ t₁) (Kbox : K∈Icc k₀ k₁) (tp : 0<t₀) (kp : 0≤k₀)
    (valid : 2*t₁*k₁≤1) : M∈Icc (curvatureMass t₁ k₁) (curvatureMass t₀ k₀) := by
  have T := capDepth_positive (M:=M) hr
  have upper := T.trans_le Tbox.2
  have V : 2*capDepth M r*k₀≤1 := calc
    _ ≤ 2*t₁*k₀ := mul_le_mul_of_nonneg_right (by linarith only [Tbox.2]) kp
    _ ≤ 2*t₁*k₁ := mul_le_mul_of_nonneg_left (Kbox.1.trans Kbox.2) (by positivity)
    _ ≤ _ := valid
  have eq := (curvature_thermometry hM hr rR data).1
  refine ⟨?_,?_⟩
  · calc _ ≤ curvatureMass (capDepth M r) k₁ := curvatureMass_height_order T Tbox.2 (kp.trans (Kbox.1.trans Kbox.2)) valid
         _ ≤ curvatureMass (capDepth M r) K := curvatureMass_curvature_order T Kbox.2
         _ = _ := eq.symm
  · calc _ = curvatureMass (capDepth M r) K := eq
         _ ≤ curvatureMass (capDepth M r) k₀ := curvatureMass_curvature_order T Kbox.1
         _ ≤ _ := curvatureMass_height_order tp Tbox.1 kp V

#print axioms certified_mass_interval
end AdS4CFT3.DiskThermal.BlackBrane
