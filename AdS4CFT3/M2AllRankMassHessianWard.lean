import AdS4CFT3.M2AllRankSourceDomination
import AdS4CFT3.M2AllRankTrueShiftedMinor
/-! # Independent all-N mass Hessian / protected two-point Ward matching
The matrix-model side is the genuine hyperbolic Cauchy density with one
mass displacement 2b and the independent real FI Fourier phase. The
operator side is the original two-slot fundamental color sewing, not
defined as a mass derivative. In unit elementary-jump convention,
Z''(0)=−2 Z ⟨Tr X² Tr Y²⟩. The freely normalized center contributes
one to −Z''/Z, or one half to the quadratic norm. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.M2AllRankOrdered
open MassGas Oscillatory QuantumGas MeasureTheory
variable {N:ℕ}

/-- Both input sources stay independent. b is half the mass displacement
in the native Cauchy links and ζ is the physical FI variable. -/
def shiftedPartition (N:ℕ)(ζ b:ℝ):ℂ:=(N.factorial:ℂ)⁻¹*∫x:Vec N,twist (-ζ) x*(shiftedMinor b x:ℂ)

theorem integral_uses_original_kernel (ζ b:ℝ):
    shiftedPartition N ζ b=unnormalized ζ (fun x:Vec N=>(mirrorMask b x:ℂ)):=by
  unfold shiftedPartition unnormalized gasWeight
  simp only [original_shifted_minor,Complex.ofReal_mul,mul_assoc]

theorem recover_FI_partition (ζ:ℝ):shiftedPartition N ζ 0=partition 1 N (2*ζ):=by
  rw [integral_uses_original_kernel];simp only [zero_mask,Complex.ofReal_one,unnormalized_vacuum]

theorem first_shift_response (ζ b:ℝ):
    HasDerivAt (shiftedPartition N ζ) (unnormalized ζ (fun x:Vec N=>(maskFirst b x:ℂ))) b:=by
  rw [show shiftedPartition N ζ=(fun t=>unnormalized ζ (fun x:Vec N=>(mirrorMask t x:ℂ))) from
    funext (fun t=>integral_uses_original_kernel ζ t)]
  exact differentiate_cloud_gas _ _ _ _ tame_mirror_mask first_spatial_cont ((N:ℝ)^2)
    (fun t x=>(uniform_mask_jet t x).1) true_mask_first

theorem second_shift_response (ζ b:ℝ):
    HasDerivAt (deriv (shiftedPartition N ζ)) (unnormalized ζ (fun x:Vec N=>(maskSecond b x:ℂ))) b:=by
  rw [show deriv (shiftedPartition N ζ)=(fun t=>unnormalized ζ (fun x:Vec N=>(maskFirst t x:ℂ))) from
    funext (fun t=>(first_shift_response ζ t).deriv)]
  exact differentiate_cloud_gas _ _ _ _ tame_mirror_first second_spatial_cont ((N:ℝ)^4+(N:ℝ)^2)
    (fun t x=>(uniform_mask_jet t x).2) true_mask_second

theorem unnormalized_weighted (ζ:ℝ)(z:ℂ)(F:Vec N→ℂ):
    unnormalized ζ (fun x=>z*F x)=z*unnormalized ζ F:=by
  have e(x:Vec N):gasWeight ζ x*(z*F x)=z*(gasWeight ζ x*F x):=by ring
  simp only [unnormalized,e,integral_const_mul];ring

theorem FI_susceptibility_unnormalized (ζ:ℝ):
    deriv (shiftedPartition N ζ) 0=0 ∧ deriv (deriv (shiftedPartition N ζ)) 0=
      -2*unnormalized ζ (fun x:Vec N=>(quadraticWick x:ℂ)):=by
  constructor
  · rw [(first_shift_response ζ 0).deriv]
    simp only [fun x:Vec N=>(genuine_Hessian_equals_Wick x).1,Complex.ofReal_zero,unnormalized,mul_zero,
      integral_zero]
  · rw [(second_shift_response ζ 0).deriv]
    simp only [fun x:Vec N=>(genuine_Hessian_equals_Wick x).2,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_ofNat,unnormalized_weighted]

/-- No division by the Cauchy determinant at a field configuration;
the optional normalized form uses only the global physical partition. -/
theorem physical_hessian_two_point (ζ:ℝ):
    normalized ζ (fun x:Vec N=>(quadraticWick x:ℂ))=
      -(deriv (deriv (shiftedPartition N ζ)) 0)/(2*partition 1 N (2*ζ)):=by
  rw [(FI_susceptibility_unnormalized ζ).2]
  unfold normalized
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem integrated_addition (ζ:ℝ)(F G:Vec N→ℂ)(f:Tame F)(g:Tame G):
    unnormalized ζ (fun x=>F x+G x)=unnormalized ζ F+unnormalized ζ G:=by
  simp only [unnormalized,mul_add,integral_add (absolute_convergence ζ f) (absolute_convergence ζ g)]

theorem quadratic_is_tame:Tame (fun x:Vec N=>(quadraticWick x:ℂ)):=by
  have eq(x:Vec N):(quadraticWick x:ℂ)=(sechSum 0 x:ℂ)*(1/2):=by
    simp only [quadratic_integrand,sechSum,add_zero,Complex.ofReal_div,Complex.ofReal_ofNat];ring
  simp_rw [eq]
  apply Tame.mul _ (tame_const _)
  refine ⟨Complex.continuous_ofReal.comp (spatial_curve_cont 0),(N:ℝ)^2,sq_nonneg _,fun x=>?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (curvature_bound 0 x).1];exact (curvature_bound 0 x).2

theorem source_hessian_separates_center (h:0<N)(ζ:ℝ):
    deriv (deriv (shiftedPartition N ζ)) 0=
      -2*unnormalized ζ (fun x:Vec N=>(tracelessQuadraticWick x:ℂ))-partition 1 N (2*ζ):=by
  have split(x:Vec N):(tracelessQuadraticWick x:ℂ)=(quadraticWick x:ℂ)+(-1/2:ℂ):=by
    rw [separate_relative_quadratic h,quadratic_integrand];push_cast;ring
  have const:unnormalized ζ (fun _:Vec N=>(-1/2:ℂ))=(-1/2)*partition 1 N (2*ζ):=by
    have e:=unnormalized_weighted ζ (-1/2) (fun _:Vec N=>(1:ℂ));simpa only [mul_one,unnormalized_vacuum] using e
  rw [(FI_susceptibility_unnormalized ζ).2,show (fun x:Vec N=>(tracelessQuadraticWick x:ℂ))=
    (fun x:Vec N=>(quadraticWick x:ℂ)+(-1/2:ℂ)) from funext split,
    integrated_addition _ _ _ quadratic_is_tame (tame_const _),const];ring

#print axioms first_shift_response
#print axioms physical_hessian_two_point
#print axioms source_hessian_separates_center
end AdS4CFT3.M2AllRankOrdered
