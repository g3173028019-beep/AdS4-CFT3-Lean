import AdS4CFT3.HydroElectricRNScalarCutoffGeometry
import AdS4CFT3.HydroElectricRNScalarIntrinsicCurvature
/-!
# Vanishing linear expansion of all three geometric cutoff terms

At the local time origin S=r. On the e=Hubble branch the true lapse,
its normal derivative and its time derivative are B=U−2er, Br=P−2e,
Bt=eC. The RN identity rP−2U=C cancels the time-eigenvalue. Both the
curvature-counterterm and shear-free extrinsic contributions therefore
have zero linear variation *separately* on any exterior timelike cutoff.
-/
noncomputable section
set_option maxHeartbeats 370000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Scalar

def branch (U r e:ℝ):ℝ:=U-2*e*r
def tip (U P C r e:ℝ):ℝ:=kTime (branch U r e) (e*C) (P-2*e) r (e*r) 1
def side (U P C r e:ℝ):ℝ:=kSpace (branch U r e) (e*C) (P-2*e) r (e*r) 1

theorem branch_d (U r:ℝ):HasDerivAt (branch U r) (-2*r) 0:=by
  apply ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const r).const_sub U).congr_deriv;ring

theorem near_timelike {U:ℝ} (up:0<U) (r:ℝ):∀ᶠ e in 𝓝 (0:ℝ),0<branch U r e:=by
  apply (branch_d U r).continuousAt.eventually (Ioi_mem_nhds ?_)
  simpa [branch] using up

theorem normal_d {U:ℝ} (up:0<U) (r:ℝ):
    HasDerivAt (fun e=>Real.sqrt (branch U r e)) (-r/Real.sqrt U) 0 := by
  have h:branch U r 0≠0:=by simpa [branch] using up.ne'
  apply ((branch_d U r).sqrt h).congr_deriv;simp only [branch,mul_zero,zero_mul,sub_zero];ring

theorem rates_zero {r U:ℝ} (rp:0<r) (up:0<U) {P C:ℝ} (rel:r*P-2*U=C) :
    HasDerivAt (tip U P C r) 0 0 ∧ HasDerivAt (side U P C r) 0 0 := by
  have X:=hasDerivAt_id' (0:ℝ);have B:=branch_d U r;have S:=normal_d up r
  have sr:=Real.sqrt_pos_of_pos up;have sq:=Real.sq_sqrt up.le
  have bn:branch U r 0≠0:=by simpa [branch] using up.ne'
  have dn:2*Real.sqrt (branch U r 0)≠0:=by simpa [branch] using (show 2*Real.sqrt U≠0 by positivity)
  have dnr:r*Real.sqrt (branch U r 0)≠0:=by simpa [branch] using (mul_ne_zero rp.ne' sr.ne')
  have A:HasDerivAt (fun e=>timeRate (branch U r e) (e*C) (P-2*e)) 0 0:=by
    apply ((((X.const_mul 2).const_sub P).fun_sub ((X.mul_const C).fun_div B bn)).fun_div (S.const_mul 2) dn).congr_deriv
    simp only [branch,mul_zero,zero_mul,sub_zero,one_mul,mul_one,zero_sub,sub_neg_eq_add,add_zero]
    field_simp [rp.ne',up.ne',sr.ne'];generalize Real.sqrt U=s at *;rw [←rel,←sq];ring
  have E:HasDerivAt (fun e=>spaceRate (branch U r e) r (e*r) 1) 0 0:=by
    apply (((X.mul_const r).fun_add (B.mul_const 1)).fun_div (S.const_mul r) dnr).congr_deriv
    simp only [branch,mul_zero,zero_mul,sub_zero,zero_add,mul_one,one_mul]
    field_simp [rp.ne',up.ne',sr.ne'];generalize Real.sqrt U=s at *;rw [←sq];ring
  constructor
  · apply A.congr_of_eventuallyEq;filter_upwards [near_timelike up r] with e ep
    exact (cutoff_curvatures ep rp _ _ _ _).1
  · apply E.congr_of_eventuallyEq;filter_upwards [near_timelike up r] with e ep
    exact (cutoff_curvatures ep rp _ _ _ _).2.1

theorem curvature_rates_zero {r U:ℝ} (rp:0<r) (up:0<U) (C:ℝ) (Btt:ℝ→ℝ):
    HasDerivAt (fun e=>Intrinsic.einstein (branch U r e) (e*C) (Btt e) r e 1) 0 0 ∧
    HasDerivAt (fun e=>Intrinsic.einstein (branch U r e) (e*C) (Btt e) r e 2) 0 0 := by
  have X:=hasDerivAt_id' (0:ℝ);have B:=branch_d U r
  have bn:branch U r 0≠0:=by simpa [branch] using up.ne'
  have K:HasDerivAt (fun e:ℝ=> -e^2/branch U r e) 0 0:=by
    apply ((X.fun_pow 2).neg.fun_div B bn).congr_deriv;simp
  have L:HasDerivAt (fun e:ℝ=>e*(e*C)/(2*(branch U r e)^2)) 0 0:=by
    apply ((X.fun_mul (X.mul_const C)).fun_div ((B.fun_pow 2).const_mul 2) (by positivity)).congr_deriv;simp
  constructor
  · apply K.congr_of_eventuallyEq;filter_upwards [near_timelike up r] with e ep
    exact (Intrinsic.actual_einstein ep.ne' rp.ne' _ _ _).1
  · have sum:HasDerivAt (fun e:ℝ=> -e^2/branch U r e+e*(e*C)/(2*(branch U r e)^2)) 0 0:=by simpa only [zero_add] using K.fun_add L
    apply sum.congr_of_eventuallyEq;filter_upwards [near_timelike up r] with e ep
    exact (Intrinsic.actual_einstein ep.ne' rp.ne' _ _ _).2.1

end AdS4CFT3.Planar.Hydro.FluidGravity.Scalar
