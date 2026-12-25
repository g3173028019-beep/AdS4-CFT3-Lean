import AdS4CFT3.AnnularRTChargeCharacteristic
import AdS4CFT3.AnnularRTWaistDerivatives

/-!
# Boundary current in the first variation of the connected saddle

After the perimeter divergence is removed, varying the turning sine
produces a finite *total angular derivative* in addition to charge
times the boundary-width variation. Its primitive is smooth even at
the turning point and the conformal boundary, and vanishes at both.
This derives, rather than assumes, the annular first law.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def endpointVariation (a s : ℝ) := cos s*sin s/(a^2*sqrt (gapA a s)*(sqrt (gapA a s)+sqrt (gapB a s)))

theorem endpoint_current_cont {a : ℝ} (A : a∈Ioo (0:ℝ) 1) : Continuous (endpointVariation a) := by
  have g : Continuous (gapA a) := continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))
  have b : Continuous (gapB a) := continuous_const.add (continuous_const.mul (continuous_sin.pow 2))
  apply (continuous_cos.mul continuous_sin).div ((continuous_const.mul g.sqrt).mul (g.sqrt.add b.sqrt))
  intro s
  have r := sqrt_pos.mpr ((ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s))
  exact (mul_pos (mul_pos (sq_pos_of_pos A.1) r) (add_pos_of_pos_of_nonneg r (sqrt_nonneg _))).ne'

theorem endpoint_current_form {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) (π/2)) :
    endpointVariation a s=intercept (zeta a s) (waistCharge a)*sin s-angleCounter (a^2) s := by
  let R := sqrt (gapA a s)
  let B := sqrt (gapB a s)
  have rp : 0<R := sqrt_pos.mpr ((ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s))
  have bp : 0<B := sqrt_pos.mpr (zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s))
  have sp := sin_pos_of_pos_of_lt_pi S.1 (S.2.trans (by linarith only [pi_pos]))
  have cp := cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos,S.1],S.2⟩
  have E : B^2-R^2=sin s^2 := by
    dsimp [B,R]; rw [sq_sqrt (sqrt_pos.mp bp).le,sq_sqrt (sqrt_pos.mp rp).le]; unfold gapB gapA ang; ring
  have e : sin s^2/(R+B)=B-R := (div_eq_iff (add_pos rp bp).ne').mpr (by nlinarith only [E])
  calc endpointVariation a s=cos s/(a^2*sin s)*(sin s^2/(R+B)/R) := by
         change cos s*sin s/(a^2*R*(R+B))=_; field_simp [A.1.ne',rp.ne',sp.ne',(add_pos rp bp).ne'] <;> ring
       _ = _ := by
         rw [e]; unfold intercept; rw [turn_margin_factor A,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,abs_of_pos cp,gapA_chart]
         change cos s/(a^2*sin s)*((B-R)/R)=cos s*B/((a*sin s)^2*R)*sin s-cos s/(a^2*sin s)
         field_simp [A.1.ne',sp.ne',rp.ne'] <;> ring

theorem unsubtracted_waist_derivative {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (sp : sin s≠0) :
    HasDerivAt (fun x:ℝ=>1/(x*sin s^2)) (-(1/(a^2*sin s^2))) a := by
  apply ((hasDerivAt_const a (1:ℝ)).fun_div ((hasDerivAt_id' a).mul_const (sin s^2)) (mul_ne_zero A.1.ne' (pow_ne_zero 2 sp))).congr_deriv
  field_simp [sp,A.1.ne'] <;> ring

theorem first_variation_current {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) (π/2)) :
    HasDerivAt (endpointVariation a) (paramSlope finiteSurface a s-waistCharge a*paramSlope waistSpeed a s) s := by
  let t := zeta a s
  let q := waistCharge a
  let v := tVelocity a s
  let h := intercept t q
  let p := branchSlope t q
  let y := interceptT t q
  have I : s∈Ioo (0:ℝ) π := ⟨S.1,S.2.trans (by linarith only [pi_pos])⟩
  have T := zeta_interior A I
  have cs := cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos,S.1],S.2⟩
  have ss := sin_pos_of_pos_of_lt_pi I.1 I.2
  have M : 0<margin t q := by
    rw [show margin t q=cos s^2*gapB a s from turn_margin_factor A s]
    exact mul_pos (sq_pos_of_pos cs) (zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s))
  have slope : v*p=waistSpeed a s := by
    have E := slope_regularization A cs.ne'
    rw [abs_of_pos (show 0<tVelocity a s from mul_pos A.1 cs)] at E
    exact E
  have Zs := tVelocity_is_derivative a s
  have Za : HasDerivAt (fun x=>zeta x s) (sin s) a := by simpa only [zeta,one_mul] using (hasDerivAt_id' a).mul_const (sin s)
  have Va : HasDerivAt (fun x=>tVelocity x s) (cos s) a := by simpa only [tVelocity,one_mul] using (hasDerivAt_id' a).mul_const (cos s)
  have Hs := intercept_chain Zs (hasDerivAt_const s q) T M
  have Ha := intercept_chain Za (waist_charge_d A) T M
  have qD := waist_charge_d A
  have W := waist_partial waist_speed_regular A s
  have J := ((qD.fun_mul W).fun_add (Ha.fun_mul Va)).fun_sub (unsubtracted_waist_derivative A ss.ne')
  have JE : HasDerivAt (fun x=>finiteSurface x s)
    ((chargeRate a*waistSpeed a s+q*paramSlope waistSpeed a s)+((y*sin s-p*chargeRate a)*v+h*cos s)-(-(1/(a^2*sin s^2)))) a := by
    apply J.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds A] with x X
    have R := renormalized_integrand X I
    rw [saturated_angular_support X S] at R
    exact R.symm
  have JF := (waist_partial finite_surface_regular A s).unique JE
  have PS := (Hs.fun_mul (hasDerivAt_sin s)).fun_sub (angleCounter_deriv (sq_pos_of_pos A.1) I)
  apply (PS.congr_of_eventuallyEq (by filter_upwards [isOpen_Ioo.mem_nhds S] with x X; exact endpoint_current_form A X)).congr_deriv
  change (y*v-p*0)*sin s+h*cos s-(-(1/(a^2*sin s^2)))=paramSlope finiteSurface a s-q*paramSlope waistSpeed a s
  rw [JF]; linear_combination (norm:=ring_nf) chargeRate a*slope

#print axioms first_variation_current
end AdS4CFT3.AnnularRT
