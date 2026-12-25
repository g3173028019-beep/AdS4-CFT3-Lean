import AdS4CFT3.DiskQESAngularRadialPointwiseExistenceCriterion

/-!
# Actual radial saturation derivative for general smooth independent state sources

The normalized saturation fraction is the exact
rational expression t⁴ J(t)²/(1−t²), where J'=εF.
Its derivative follows from the actual tail integral
and physical weight. If the supplied source is
differentiable at an interior saturation peak, then
the derivative of the actual saturation is itself
differentiable there. This needs only local source
regularity, not global C² bounds or a special
constant-source polynomial.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def radialSaturationRational (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):ℝ:=
  t^4*(radialAffineStateCurrent eps F t)^2/(1-t^2)

theorem actual_radial_saturation_rational (eps : ℝ) (F : ℝ→ℝ) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1):
    radialActualSaturation eps F t=radialSaturationRational eps F t := by
  unfold radialActualSaturation radialSaturationRational radialWeight ang
  have P:0<1-t^2:=ang_pos T
  field_simp [T.1.ne',P.ne']

def radialSaturationDerivative (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):ℝ:=
  ((4*t^3*(radialAffineStateCurrent eps F t)^2+t^4*(2*radialAffineStateCurrent eps F t*(eps*F t)))*(1-t^2)-
    t^4*(radialAffineStateCurrent eps F t)^2*(0-2*t))/(1-t^2)^2

theorem actual_radial_saturation_hasDerivAt {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (radialActualSaturation eps F) (radialSaturationDerivative eps F t) t := by
  have A:=general_radial_current_derivative S eps T
  have B:=((hasDerivAt_id t).pow 4).mul (A.pow 2)
  have C:HasDerivAt (fun x:ℝ=>1-x^2) (0-2*t) t:=by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2) using 1
    all_goals first | rfl | (dsimp; norm_num) | (simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one];ring)
  have B0:HasDerivAt (fun x=>x^4*(radialAffineStateCurrent eps F x)^2)
      (4*t^3*(radialAffineStateCurrent eps F t)^2+t^4*(2*radialAffineStateCurrent eps F t*(eps*F t))) t:=by
    convert B using 1
    all_goals first | rfl | (simp only [Pi.mul_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one])
  have E:HasDerivAt (radialSaturationRational eps F) (radialSaturationDerivative eps F t) t:=
    B0.div C (ang_pos T).ne'
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  exact actual_radial_saturation_rational eps F X

theorem actual_radial_saturation_derivative_differentiable_at_smooth_source {F : ℝ→ℝ}
    (S : PrescribedRadialAffineSource F) (eps : ℝ) {a : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (D : DifferentiableAt ℝ F a):
    DifferentiableAt ℝ (deriv (radialActualSaturation eps F)) a := by
  have J:= (general_radial_current_derivative S eps A).differentiableAt
  have P:0<1-a^2:=ang_pos A
  have c (v:ℝ):DifferentiableAt ℝ (fun _ :ℝ=>v) a:=differentiableAt_const _
  have Id:DifferentiableAt ℝ (fun x:ℝ=>x) a:=differentiableAt_id
  have W: DifferentiableAt ℝ (fun t:ℝ=>1-t^2) a:=(c 1).sub (Id.pow 2)
  have K:DifferentiableAt ℝ (radialSaturationDerivative eps F) a:=by
    unfold radialSaturationDerivative
    exact (((((c 4).mul (Id.pow 3)).mul (J.pow 2)).add
      ((Id.pow 4).mul (((c 2).mul J).mul ((c eps).mul D)))).mul W |>.sub
      (((Id.pow 4).mul (J.pow 2)).mul ((c 0).sub ((c 2).mul Id)))).div
      (W.pow 2) (pow_ne_zero _ P.ne')
  apply K.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds A.1 A.2] with t T
  exact (actual_radial_saturation_hasDerivAt S eps T).deriv

#print axioms actual_radial_saturation_hasDerivAt
#print axioms actual_radial_saturation_derivative_differentiable_at_smooth_source
end AdS4CFT3.DiskQES.Angular
