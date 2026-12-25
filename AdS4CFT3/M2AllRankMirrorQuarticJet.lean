import AdS4CFT3.M2AllRankPairedMassShift
/-! # Fourth mass jet of the microscopic Cauchy determinant at finite rank
Use the actual displacement of each ordered Cauchy link, not an
abstract even partition. Third and fourth logarithmic scores are built
by summing the differentiated thermal kernels. At zero displacement
the answer is 3(Σsech²)² − 4Σsech² + 6Σsech⁴. The two distinct
quartic thermal contact functions are not interchanged. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset Real Oscillatory
open M2FIRankTwo (sech)
variable {N:ℕ}
def slopeSum (b:ℝ)(x:Vec N):ℝ:=∑p:Fin N×Fin N,M2FIRankTwo.slope 2 (pairGap x p+b)
def curveSum (b:ℝ)(x:Vec N):ℝ:=∑p:Fin N×Fin N,M2FIRankTwo.curve 2 (pairGap x p+b)
def quarticContact (b:ℝ)(x:Vec N):ℝ:=∑p:Fin N×Fin N,sech (pairGap x p+b)^4

theorem curvature_has_slope (b:ℝ)(x:Vec N):HasDerivAt (fun t=>sechSum t x) (slopeSum b x) b:=by
  apply HasDerivAt.fun_sum;intro p _
  simpa only [Function.comp_def,id_eq,mul_one,M2FIRankTwo.kernel] using!
    (M2FIRankTwo.kernel_deriv 2 (pairGap x p+b)).comp b ((hasDerivAt_id b).const_add (pairGap x p))

theorem slope_has_curve (b:ℝ)(x:Vec N):HasDerivAt (fun t=>slopeSum t x) (curveSum b x) b:=by
  apply HasDerivAt.fun_sum;intro p _
  simpa only [Function.comp_def,id_eq,mul_one] using!
    (M2FIRankTwo.slope_deriv 2 (pairGap x p+b)).comp b ((hasDerivAt_id b).const_add (pairGap x p))

theorem curve_thermal_evaluation (b:ℝ)(x:Vec N):
    curveSum b x=4*sechSum b x-6*quarticContact b x:=by
  simp only [curveSum,sechSum,quarticContact,M2FIRankTwo.curve,M2FIRankTwo.kernel,
    Finset.mul_sum,Finset.sum_sub_distrib]
  norm_num

def thirdBell (b:ℝ)(x:Vec N):ℝ:= -(tanhSum b x)^3+3*tanhSum b x*sechSum b x-slopeSum b x
def fourthBell (b:ℝ)(x:Vec N):ℝ:=tanhSum b x^4-6*tanhSum b x^2*sechSum b x+
    3*sechSum b x^2+4*tanhSum b x*slopeSum b x-curveSum b x
def maskThird (b:ℝ)(x:Vec N):ℝ:=mirrorMask b x*thirdBell b x
def maskFourth (b:ℝ)(x:Vec N):ℝ:=mirrorMask b x*fourthBell b x

theorem genuine_third (b:ℝ)(x:Vec N):
    HasDerivAt (fun t=>maskSecond t x) (maskThird b x) b:=by
  have t:=score_hasDeriv b x;have s:=curvature_has_slope b x
  apply ((true_mask_first b x).mul ((t.pow 2).sub s)).congr_deriv
  unfold maskFirst maskThird thirdBell;dsimp only [Pi.pow_apply,Pi.sub_apply];ring

theorem genuine_fourth (b:ℝ)(x:Vec N):
    HasDerivAt (fun t=>maskThird t x) (maskFourth b x) b:=by
  have t:=score_hasDeriv b x;have s:=curvature_has_slope b x
  have r:=slope_has_curve b x
  have z:=(((t.pow 3).neg.add ((t.const_mul 3).mul s)).sub r)
  apply ((true_mask_first b x).mul z).congr_deriv
  unfold maskFirst maskFourth fourthBell;dsimp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.mul_apply];ring

theorem skew_sum_at_zero (x:Vec N):slopeSum 0 x=0:=by
  let f(p:Fin N×Fin N):ℝ:=M2FIRankTwo.slope 2 (pairGap x p)
  have rev(p:Fin N×Fin N):f p.swap= -f p:=by
    dsimp only [f];rw [reverse_gap];simp [M2FIRankTwo.slope,M2FIRankTwo.kernel,M2FIRankTwo.sech] <;>ring
  have e:=Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) f
  change (∑p:Fin N×Fin N,f p.swap)=∑p:Fin N×Fin N,f p at e
  simp only [rev,sum_neg_distrib] at e
  simpa only [slopeSum,add_zero] using (show (∑p:Fin N×Fin N,f p)=0 by linarith)

theorem centered_fourth_mass_jet (x:Vec N):maskThird 0 x=0 ∧
    maskFourth 0 x=3*sechSum 0 x^2-4*sechSum 0 x+6*quarticContact 0 x:=by
  simp only [maskThird,thirdBell,maskFourth,fourthBell,zero_mask,balanced_first_score,skew_sum_at_zero,
    curve_thermal_evaluation];constructor <;>ring

theorem physical_configuration_jet (x:Vec N):
    deriv (deriv (deriv (deriv (fun b=>mirrorMask b x)))) 0=
      3*sechSum 0 x^2-4*sechSum 0 x+6*quarticContact 0 x:=by
  rw [show deriv (fun b=>mirrorMask b x)=(fun b=>maskFirst b x) from funext (fun b=>(true_mask_first b x).deriv),
    show deriv (fun b=>maskFirst b x)=(fun b=>maskSecond b x) from funext (fun b=>(true_mask_second b x).deriv),
    show deriv (fun b=>maskSecond b x)=(fun b=>maskThird b x) from funext (fun b=>(genuine_third b x).deriv),
    (genuine_fourth 0 x).deriv,(centered_fourth_mass_jet x).2]

#print axioms genuine_fourth
#print axioms physical_configuration_jet
end AdS4CFT3.M2AllRankOrdered
