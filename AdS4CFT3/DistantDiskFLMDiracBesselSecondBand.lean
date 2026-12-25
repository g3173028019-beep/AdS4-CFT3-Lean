import AdS4CFT3.DistantDiskFLMDiracBesselFirstSubleading

/-!
# Next higher mass: two local counterterms of the true Bessel mode

For 1<ν<2 the derivative of x^ν K_ν(x) is −x times the lower
scaled kernel. Consequently subtracting the two local terms
A_ν − (A_{ν−1}/2)x² leaves a true x^(2ν) term, whose coefficient
is obtained from the preceding interval without any assumption
of asymptotic series convergence. It is again 2^(−ν−1)Γ(−ν).
For the regular spinor component f, this is the second mass
interval 3/2<m<5/2 and gives the next required source subtraction.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel

def scaledSecondResidual (ν x : ℝ) :=
  scaledKernel ν x-leadingCoeff ν+leadingCoeff (ν-1)/2*x^2
def thirdCoeff (ν : ℝ) := -secondCoeff (ν-1)/(2*ν)

theorem scaledKernel_step_d {x : ℝ} (X : 0<x) (ν : ℝ) :
    HasDerivAt (scaledKernel ν) (-x*scaledKernel (ν-1) x) x := by
  apply (scaledKernel_d X ν).congr_deriv
  unfold scaledKernel
  rw [rpow_sub X ν 1,rpow_one]; field_simp [X.ne'] <;> ring

theorem secondResidual_d {x : ℝ} (X : 0<x) (ν : ℝ) :
    HasDerivAt (scaledSecondResidual ν) (-(x*(scaledKernel (ν-1) x-leadingCoeff (ν-1)))) x := by
  have A:=(scaledKernel_step_d X ν).sub_const (leadingCoeff ν)
  have B:=((hasDerivAt_id' x).fun_pow 2).const_mul (leadingCoeff (ν-1)/2)
  unfold scaledSecondResidual; apply (A.fun_add B).congr_deriv
  norm_num; ring

theorem secondResidual_zero {ν : ℝ} (N : 1<ν) :
    Tendsto (scaledSecondResidual ν) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have A:=(scaled_first_limit (show 0<ν by linarith only [N])).sub_const (leadingCoeff ν)
  have B:=((continuous_pow 2).continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))).const_mul (leadingCoeff (ν-1)/2)
  change Tendsto (fun x:ℝ=>scaledKernel ν x-leadingCoeff ν+leadingCoeff (ν-1)/2*x^2) _ _
  simpa using A.add B

theorem actual_second_band {ν : ℝ} (N : 1<ν) (U : ν<2) :
    Tendsto (fun x:ℝ=>scaledSecondResidual ν x/x^(2*ν))
      (𝓝[>] (0:ℝ)) (𝓝 (thirdCoeff ν)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT
    (f':=fun x=> -(x*(scaledKernel (ν-1) x-leadingCoeff (ν-1))))
    (g':=fun x=>(2*ν)*x^(2*ν-1))
  · filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    exact secondResidual_d X ν
  · filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    exact Real.hasDerivAt_rpow_const (Or.inl X.ne')
  · filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith only [N])) (rpow_pos_of_pos X _).ne'
  · exact secondResidual_zero N
  · have J := (continuousAt_rpow_const 0 (2*ν) (Or.inr (by linarith only [N]))).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
    rw [zero_rpow (by linarith only [N] : 2*ν≠0)] at J; exact J
  · have H:=((subleading_limit (show 0<ν-1 by linarith only [N]) (show ν-1<1 by linarith only [U])).neg).div_const (2*ν)
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    have E : x^(2*ν-1)=x^(2*(ν-1))*x := by
      calc x^(2*ν-1)=x^(2*(ν-1)+1):=by congr 1; ring
         _=x^(2*(ν-1))*x:=by rw [rpow_add X,rpow_one]
    rw [E]; field_simp [(rpow_pos_of_pos X (2*(ν-1))).ne',X.ne',(show ν≠0 by linarith only [N])] <;> ring

theorem third_gamma_coefficient {ν : ℝ} (N : 1<ν) (U : ν<2) :
    thirdCoeff ν=(2:ℝ)^(-ν-1)*Gamma (-ν) := by
  unfold thirdCoeff
  rw [second_gamma_coefficient (by linarith only [N]) (by linarith only [U])]
  have H:=Gamma_add_one (show -ν≠0 by linarith only [N])
  rw [show -(ν-1)= -ν+1 by ring,H,show -ν+1-1=(-ν-1)+1 by ring,rpow_add zero_lt_two,rpow_one]
  field_simp [(show ν≠0 by linarith only [N])] <;> ring

#print axioms actual_second_band
#print axioms third_gamma_coefficient
end AdS4CFT3.DistantDiskFLM.DiracBessel
