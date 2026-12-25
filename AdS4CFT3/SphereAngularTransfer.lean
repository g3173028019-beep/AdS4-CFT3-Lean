import AdS4CFT3.SphereAngularMeasure
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Transfer of the true round angular Laplacian to a harmonic, including
endpoint terms: one exact Wronskian integral, no singular polar integration. -/
namespace AdS4CFT3.Scalar.SphereFlow
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

def sphericalL (f:ℝ→ℝ)(t:ℝ):ℝ:=(1-t^2)*deriv (deriv f) t-3*t*deriv f t

theorem angular_defect_zero (l:ℕ)(f:ℝ→ℝ)(hf:∀x:ℝ,ContDiffAt ℝ 2 f (cos x)):
    angularLinear l (fun x=>sphericalL f (cos x)+(l:ℝ)*(l+2)*f (cos x))=0:=by
  let n:ℝ:=(l:ℝ)+1
  let H:=fun x:ℝ=>sin x*f (cos x)
  have CH:ContDiff ℝ 2 H:=contDiff_iff_contDiffAt.mpr fun x=>contDiff_sin.contDiffAt.mul ((hf x).comp x contDiff_cos.contDiffAt)
  have CD:ContDiff ℝ 1 (deriv H):=contDiff_succ_iff_deriv.mp CH |>.2.2
  have CDD:Continuous (deriv (deriv H)):=contDiff_one_iff_deriv.mp CD |>.2
  have FD (x:ℝ):HasDerivAt f (deriv f (cos x)) (cos x):=((hf x).differentiableAt (by norm_num)).hasDerivAt
  have FDD (x:ℝ):HasDerivAt (deriv f) (deriv (deriv f) (cos x)) (cos x):=(((hf x).derivWithin (m:=1) (by norm_num)).differentiableAt_one).hasDerivAt
  have ED:deriv H=fun x=>cos x*f (cos x)-sin x^2*deriv f (cos x):=by
    ext x;have T:=((hasDerivAt_sin x).mul ((FD x).comp x (hasDerivAt_cos x))).deriv
    change deriv (fun a=>sin a*f (cos a)) x=_;convert T using 1 <;> first | rfl | (simp only[Function.comp_apply];ring)
  have J (x:ℝ):deriv (deriv H) x+H x=sin x*sphericalL f (cos x):=by
    have T:=(((hasDerivAt_cos x).mul ((FD x).comp x (hasDerivAt_cos x))).sub (((hasDerivAt_sin x).pow 2).mul ((FDD x).comp x (hasDerivAt_cos x)))).deriv
    have E:deriv (deriv H) x=(-sin x*f (cos x)+cos x*(deriv f (cos x)*(-sin x)))-(2*(sin x)*cos x*deriv f (cos x)+sin x^2*(deriv (deriv f) (cos x)*(-sin x))):=by
      rw[ED];convert T using 1 <;> first | rfl | (simp only[Function.comp_apply];norm_num <;> ring)
    rw[E];unfold H sphericalL
    linear_combination sin x*deriv (deriv f) (cos x)*(sin_sq_add_cos_sq x)
  let W:=fun x:ℝ=>sin (n*x)*deriv H x-n*cos (n*x)*H x
  let D:=fun x:ℝ=>sin (n*x)*(deriv (deriv H) x+n^2*H x)
  have wD (x:ℝ):HasDerivAt W (D x) x:=by
    have hH:HasDerivAt H (deriv H x) x:=((CH.differentiable (by norm_num)) x).hasDerivAt
    have hdH:=((contDiff_one_iff_deriv.mp CD).1 x).hasDerivAt
    have j:HasDerivAt (fun q:ℝ=>n*q) n x:=by simpa using (hasDerivAt_id x).const_mul n
    have w:=(((hasDerivAt_sin (n*x)).comp x j).mul hdH).sub ((((hasDerivAt_cos (n*x)).comp x j).const_mul n).mul hH)
    apply w.congr_deriv;unfold D;simp only[Function.comp_apply];ring
  have I:IntervalIntegrable D volume 0 π:=((continuous_sin.comp (continuous_const.mul continuous_id)).mul (CDD.add (CH.continuous.const_mul (n^2)))).intervalIntegrable _ _
  have A:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x (_:x∈uIcc 0 π)=>wD x) I
  have SN:sin (n*π)=0:=by simpa only[n,Nat.cast_add,Nat.cast_one] using sin_nat_mul_pi (l+1)
  have Z:(∫x in 0..π,D x)=0:=by simpa [W,H,SN] using A
  unfold angularLinear
  have E:(∫x in 0..π,sin (((l:ℝ)+1)*x)*(sin x*(sphericalL f (cos x)+(l:ℝ)*(l+2)*f (cos x))))=∫x in 0..π,D x:=by
    apply intervalIntegral.integral_congr;intro x _
    dsimp only[D];rw[show (l:ℝ)+1=n by rfl]
    have C:n^2-1=(l:ℝ)*(l+2):=by unfold n;ring
    have JJ:=J x;unfold H at JJ ⊢
    calc
      _=sin (n*x)*(sin x*sphericalL f (cos x)+(n^2-1)*(sin x*f (cos x))):=by rw[C];ring
      _=_:=by rw[←JJ];ring
  rw[E,Z,mul_zero]

#print axioms angular_defect_zero
end
end AdS4CFT3.Scalar.SphereFlow
