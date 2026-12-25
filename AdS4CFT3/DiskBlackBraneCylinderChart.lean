import AdS4CFT3.DiskBlackBraneAllTemperature

/-!
# Passing from the polar RT disk to a proper-depth meridian graph

An all-temperature disk is strictly increasing in holographic depth
and decreasing in cylindrical radius, not merely star-shaped around
the origin. The exact slope and Jacobian transform the *unexpanded*
area into the fixed-z Lagrangian ρ z⁻² √[(1−Mz³)⁻¹+(dρ/dz)²].
This is the chart in which laterally displaced boundary disks can be
compared without confusing a fixed angle with a fixed physical depth.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def cylinderRadius (R : ℝ) (u : ℝ→ℝ) (t : ℝ) := R*exp (u t)*sqrt (ang t)
def cylinderSlope (t p : ℝ) := (ang t*p-t)/(sqrt (ang t)*(1+t*p))
def heightJac (R u t p : ℝ) := R*exp u*(1+t*p)
def cylinderDensity (M z ρ s : ℝ) := ρ/z^2*sqrt (1/(1-M*z^3)+s^2)

theorem cylinderRadius_cont {m R : ℝ} {u p : ℝ→ℝ} (S : Extremal m u p) :
    ContinuousOn (cylinderRadius R u) (Icc 0 1) :=
  (continuousOn_const.mul (continuous_exp.comp_continuousOn S.continuous)).mul (continuous_sqrt.comp_continuousOn path_ang_cont.continuousOn)

theorem cylinder_height_derivative {m R t : ℝ} {u p : ℝ→ℝ} (S : Extremal m u p) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (height R u) (heightJac R (u t) t (p t)) t := by
  apply ((((S.tangent t ht).exp.const_mul R).fun_mul (hasDerivAt_id' t))).congr_deriv
  unfold heightJac; ring

theorem cylinder_radius_derivative {m R t : ℝ} {u p : ℝ→ℝ} (S : Extremal m u p) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (cylinderRadius R u) (R*exp (u t)*(ang t*p t-t)/sqrt (ang t)) t := by
  have A : HasDerivAt ang (-2*t) t := by
    apply (((hasDerivAt_id' t).fun_pow 2).const_sub 1).congr_deriv; ring
  apply (((S.tangent t ht).exp.const_mul R).fun_mul (A.sqrt (ang_pos ht).ne')).congr_deriv
  have Q := sq_sqrt (ang_pos ht).le
  field_simp [(sqrt_pos.mpr (ang_pos ht)).ne']
  linear_combination R*p t*Q

theorem cylinderSlope_negative {m t : ℝ} {u p : ℝ→ℝ} (S : Extremal m u p) (hm : 0≤m) (ht : t∈Ioo (0:ℝ) 1) :
    cylinderSlope t (p t)<0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (ang_pos ht).le (slope_nonpos S hm ht)).trans_lt ht.1))
    (mul_pos (sqrt_pos.mpr (ang_pos ht)) (incline_pos S (Ioo_subset_Ioc_self ht)))

theorem cylinder_radius_antitone {m R : ℝ} {u p : ℝ→ℝ} (S : Extremal m u p) (hm : 0≤m) (hR : 0<R) :
    StrictAntiOn (cylinderRadius R u) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cylinderRadius_cont S)
  intro t ht; rw [interior_Icc] at ht
  rw [(cylinder_radius_derivative S ht).deriv]
  apply div_neg_of_neg_of_pos _ (sqrt_pos.mpr (ang_pos ht))
  exact mul_neg_of_pos_of_neg (mul_pos hR (exp_pos _)) (sub_neg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos (ang_pos ht).le (slope_nonpos S hm ht)).trans_lt ht.1))

theorem cylinder_deriv_ratio {m R t : ℝ} {u p : ℝ→ℝ} (S : Extremal m u p) (hR : 0<R) (ht : t∈Ioo (0:ℝ) 1) :
    deriv (cylinderRadius R u) t/deriv (height R u) t=cylinderSlope t (p t) := by
  rw [(cylinder_radius_derivative S ht).deriv,(cylinder_height_derivative S ht).deriv]
  unfold cylinderSlope heightJac
  field_simp [hR.ne',(exp_pos _).ne',(sqrt_pos.mpr (ang_pos ht)).ne',(incline_pos S (Ioo_subset_Ioc_self ht)).ne'] <;> ring

theorem cylinder_density_change {M R t U p : ℝ} (hR : 0<R) (ht : t∈Ioo (0:ℝ) 1)
    (hk : load (M*R^3) t U<1) (hp : 0<1+t*p) :
    cylinderDensity M (R*exp U*t) (R*exp U*sqrt (ang t)) (cylinderSlope t p)*heightJac R U t p=
      lagrangian t (load (M*R^3) t U) p := by
  let a := R*exp U
  have ap : 0<a := mul_pos hR (exp_pos _)
  let k := load (M*R^3) t U
  have kE : M*(a*t)^3=k := by
    unfold k a load; rw [show 3*U=U+U+U by ring,exp_add,exp_add]; ring
  let s := sqrt (ang t)
  have sp : 0<s := sqrt_pos.mpr (ang_pos ht)
  have ss : s^2=ang t := sq_sqrt (ang_pos ht).le
  have q := sqrt_pos.mpr (gram_pos ht hk p)
  have XD : 0<1/(1-k)+(cylinderSlope t p)^2 := add_pos_of_pos_of_nonneg (one_div_pos.mpr (sub_pos.mpr hk)) (sq_nonneg _)
  have Y : (s*(1+t*p))^2*(1/(1-k)+(cylinderSlope t p)^2)=gram t k p := by
    unfold cylinderSlope gram
    change (s*(1+t*p))^2*(1/(1-k)+((ang t*p-t)/(s*(1+t*p)))^2)=_
    field_simp [sp.ne',hp.ne',(sub_pos.mpr hk).ne']
    rw [ss]; ring
  have J : s*(1+t*p)*sqrt (1/(1-k)+(cylinderSlope t p)^2)=sqrt (gram t k p) := by
    apply (sq_eq_sq₀ (mul_pos (mul_pos sp hp) (sqrt_pos.mpr XD)).le (sqrt_nonneg _)).mp
    rw [mul_pow,sq_sqrt XD.le,sq_sqrt (gram_pos ht hk p).le]; exact Y
  unfold cylinderDensity heightJac lagrangian
  change a*s/(a*t)^2*sqrt (1/(1-M*(a*t)^3)+(cylinderSlope t p)^2)*(a*(1+t*p))=sqrt (gram t k p)/t^2
  rw [kE,←J]; field_simp [ap.ne',ht.1.ne'] <;> ring

theorem cylinder_physical_area_form {M R t : ℝ} (hR : 0<R) {u p : ℝ→ℝ} (S : Extremal (M*R^3) u p)
    (ht : t∈Ioo (0:ℝ) 1) :
    cylinderDensity M (height R u t) (cylinderRadius R u t) (cylinderSlope t (p t))*deriv (height R u) t=
      lagrangian t (load (M*R^3) t (u t)) (p t) := by
  rw [(cylinder_height_derivative S ht).deriv]
  exact cylinder_density_change hR ht (S.exterior t (Ioo_subset_Ioc_self ht)) (incline_pos S (Ioo_subset_Ioc_self ht))

#print axioms cylinder_radius_antitone
#print axioms cylinder_physical_area_form
end AdS4CFT3.DiskThermal.BlackBrane
