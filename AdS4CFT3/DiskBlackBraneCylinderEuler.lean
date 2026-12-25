import AdS4CFT3.DiskBlackBraneCylinderChart

/-!
# Fixed-depth Euler equation and the displaced-disk comparison sign

For a cylindrical graph ρ(z) in the planar black brane the momentum
P = ρs/(z²√(A+s²)), s=dρ/dz, A=(1−Mz³)⁻¹, obeys P'=√(A+s²)/z².
The solved curvature equation follows from the actual first variation.
At equal slopes, the difference in curvatures depends only on
1/ρ₂−1/ρ₁. This exact sign is independent of the temperature and of
the common slope; it is the local contact input for disks with
separated boundary centers, not yet a global displaced-disk theorem.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def radialMetric (M z : ℝ) := 1/(1-M*z^3)
def radialMetricPrime (M z : ℝ) := 3*M*z^2/(1-M*z^3)^2
def depthRoot (M z s : ℝ) := sqrt (radialMetric M z+s^2)
def depthMomentum (M z ρ s : ℝ) := ρ*s/(z^2*depthRoot M z s)
def depthSource (M z s : ℝ) := depthRoot M z s/z^2
def depthAccel (M z ρ s : ℝ) :=
  (radialMetric M z+s^2)/ρ+2*s*(radialMetric M z+s^2)/(z*radialMetric M z)+
  s*radialMetricPrime M z/(2*radialMetric M z)

theorem radialMetric_pos {M z : ℝ} (ext : M*z^3<1) : 0<radialMetric M z := one_div_pos.mpr (sub_pos.mpr ext)

theorem radialMetric_d {M z : ℝ} (ext : M*z^3<1) : HasDerivAt (radialMetric M) (radialMetricPrime M z) z := by
  have F := (((hasDerivAt_id' z).fun_pow 3).const_mul M).const_sub 1
  apply ((hasDerivAt_const z (1:ℝ)).fun_div F (sub_pos.mpr ext).ne').congr_deriv
  unfold radialMetricPrime; ring

theorem depthRoot_pos {M z : ℝ} (ext : M*z^3<1) (s : ℝ) : 0<depthRoot M z s :=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg (radialMetric_pos ext) (sq_nonneg _))

theorem depthRoot_square {M z : ℝ} (ext : M*z^3<1) (s : ℝ) :
    (depthRoot M z s)^2=radialMetric M z+s^2 := sq_sqrt (add_nonneg (radialMetric_pos ext).le (sq_nonneg _))

theorem depthDensity_height {M z ρ s : ℝ} :
    HasDerivAt (fun x=>cylinderDensity M z x s) (depthSource M z s) ρ := by
  apply (((hasDerivAt_id' ρ).div_const (z^2)).mul_const (depthRoot M z s)).congr_deriv
  unfold depthSource; ring

theorem depthDensity_velocity {M z ρ s : ℝ} (ext : M*z^3<1) :
    HasDerivAt (cylinderDensity M z ρ) (depthMomentum M z ρ s) s := by
  have Q := (((hasDerivAt_id' s).fun_pow 2).const_add (radialMetric M z)).sqrt
    (add_pos_of_pos_of_nonneg (radialMetric_pos ext) (sq_nonneg s)).ne'
  apply (Q.const_mul (ρ/z^2)).congr_deriv
  unfold depthMomentum depthRoot; ring

private theorem curvature_factor {A g z r s a Q : ℝ} (z0 : z≠0) (r0 : r≠0) (A0 : A≠0)
    (Q0 : Q≠0) (sq : Q^2=A+s^2) :
    ((s*s+r*a)*(z^2*Q)-r*s*(2*z*Q+z^2*((g+2*s*a)/(2*Q))))/(z^2*Q)^2-Q/z^2 =
      r*A/(z^2*Q^3)*(a-((A+s^2)/r+2*s*(A+s^2)/(z*A)+s*g/(2*A))) := by
  have e : A=Q^2-s^2 := by linarith only [sq]
  subst A
  field_simp [z0,r0,A0,Q0] <;> ring

theorem depthMomentum_d {M z j : ℝ} {ρ s : ℝ→ℝ} (hz : 0<z) (hr : 0<ρ z) (ext : M*z^3<1)
    (D : HasDerivAt ρ (s z) z) (K : HasDerivAt s j z) :
    HasDerivAt (fun x=>depthMomentum M x (ρ x) (s x))
      (depthSource M z (s z)+(ρ z*radialMetric M z/(z^2*(depthRoot M z (s z))^3))*
        (j-depthAccel M z (ρ z) (s z))) z := by
  have pos := depthRoot_pos ext (s z)
  have A := radialMetric_pos ext
  have Q := ((radialMetric_d ext).fun_add (K.fun_pow 2)).sqrt (add_pos_of_pos_of_nonneg A (sq_nonneg _)).ne'
  have P := (D.fun_mul K).fun_div (((hasDerivAt_id' z).fun_pow 2).fun_mul Q) (mul_pos (sq_pos_of_pos hz) pos).ne'
  apply P.congr_deriv
  have F := curvature_factor (A:=radialMetric M z) (g:=radialMetricPrime M z) (z:=z) (r:=ρ z)
    (s:=s z) (a:=j) (Q:=depthRoot M z (s z)) hz.ne' hr.ne' A.ne' pos.ne' (depthRoot_square ext _)
  change ((s z*s z+ρ z*j)*(z^2*depthRoot M z (s z))-ρ z*s z*
    (((2:ℕ):ℝ)*z^(2-1)*1*depthRoot M z (s z)+z^2*((radialMetricPrime M z+((2:ℕ):ℝ)*(s z)^(2-1)*j)/
    (2*depthRoot M z (s z)))))/(z^2*depthRoot M z (s z))^2=_
  unfold depthSource depthAccel
  norm_num only [Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one]
  linarith only [F]

theorem depth_euler_iff {M z j : ℝ} {ρ s : ℝ→ℝ} (hz : 0<z) (hr : 0<ρ z) (ext : M*z^3<1)
    (D : HasDerivAt ρ (s z) z) (K : HasDerivAt s j z) :
    HasDerivAt (fun x=>depthMomentum M x (ρ x) (s x)) (depthSource M z (s z)) z ↔ j=depthAccel M z (ρ z) (s z) := by
  have H := depthMomentum_d hz hr ext D K
  have P := div_pos (mul_pos hr (radialMetric_pos ext)) (mul_pos (sq_pos_of_pos hz) (pow_pos (depthRoot_pos ext (s z)) 3))
  constructor
  · intro I; have W := H.unique I
    have V := (mul_eq_zero.mp (show ρ z*radialMetric M z/(z^2*depthRoot M z (s z)^3)*(j-depthAccel M z (ρ z) (s z))=0 by
      linarith only [W])).resolve_left P.ne'
    exact sub_eq_zero.mp V
  · intro e; simpa only [e,sub_self,mul_zero,add_zero] using H

theorem at_equal_slope_curvature {M z r R s : ℝ} (ext : M*z^3<1) (rp : 0<r) (rR : r<R) :
    depthAccel M z R s<depthAccel M z r s := by
  have p := add_pos_of_pos_of_nonneg (radialMetric_pos ext) (sq_nonneg s)
  have D := div_lt_div_of_pos_left p rp rR
  unfold depthAccel; linarith only [D]

#print axioms depth_euler_iff
#print axioms at_equal_slope_curvature
end AdS4CFT3.DiskThermal.BlackBrane
