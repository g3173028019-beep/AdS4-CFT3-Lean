import AdS4CFT3.M2AllRankMassHessianWard
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! # No hidden complex contact phase in the two-source unit-level gas
Reversing the real displacement transposes the full finite-N matrix.
Reflecting the Cartan variables reverses that displacement and the FI
Fourier character. This gives separate evenness, reality and all odd
origin response zeros of the genuine integral, without treating its
oscillatory integrand as positive or assuming mirror symmetry. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.M2AllRankOrdered
open Finset Matrix Oscillatory QuantumGas MassGas Real MeasureTheory
variable {N:ℕ}

theorem displacement_transpose (b:ℝ)(x:Vec N):
    displacedMatrix (-b) x=(displacedMatrix b x).transpose:=by
  ext i j
  simp only [displacedMatrix,Matrix.transpose_apply,Matrix.of_apply]
  rw [show (x i-x j)/2+ -b= -((x j-x i)/2+b) by ring,cosh_neg,mul_comm (sqrt _) (sqrt _)]

theorem shifted_density_even (b:ℝ)(x:Vec N):shiftedMinor (-b) x=shiftedMinor b x:=by
  rw [shiftedMinor,displacement_transpose,Matrix.det_transpose];rfl

theorem reflect_matrix (b:ℝ)(x:Vec N):displacedMatrix b (-x)=displacedMatrix (-b) x:=by
  ext i j
  have wt(u:ℝ):weight 1 (-u)=weight 1 u:=by simp [weight,boltz,neg_div]
  simp only [displacedMatrix,Matrix.of_apply,Pi.neg_apply,wt]
  rw [show ((-x i)-(-x j))/2+b= -((x i-x j)/2+ -b) by ring,cosh_neg]

theorem reflection_even_Cauchy (b:ℝ)(x:Vec N):shiftedMinor b (-x)=shiftedMinor b x:=by
  change (displacedMatrix b (-x)).det=_
  rw [reflect_matrix];exact shifted_density_even b x

theorem reflected_character (d:ℝ)(x:Vec N):twist d (-x)=twist (-d) x:=by
  have e:total (-x)= -total x:=by simp only [total,Pi.neg_apply,sum_neg_distrib]
  simp only [twist,e,char,mul_neg,neg_mul]

theorem determinant_even_b (ζ b:ℝ):shiftedPartition N ζ (-b)=shiftedPartition N ζ b:=by
  simp only [shiftedPartition,shifted_density_even]
theorem determinant_even_FI (ζ b:ℝ):shiftedPartition N (-ζ) b=shiftedPartition N ζ b:=by
  unfold shiftedPartition
  have eq(x:Vec N):twist (-ζ) (-x)*(shiftedMinor b (-x):ℂ)=twist (-(-ζ)) x*(shiftedMinor b x:ℂ):=by
    rw [reflected_character,reflection_even_Cauchy]
  have h:=integral_neg_eq_self (fun x:Vec N=>twist (-ζ) x*(shiftedMinor b x:ℂ)) volume
  simpa only [eq] using congrArg (fun z:ℂ=>(N.factorial:ℂ)⁻¹*z) h

theorem real_biflavored_partition (N:ℕ)(ζ b:ℝ):
    ((shiftedPartition N ζ b).re:ℂ)=shiftedPartition N ζ b:=by
  apply Complex.conj_eq_iff_re.mp
  have localConj(x:Vec N):conj (twist (-ζ) x*(shiftedMinor b x:ℂ))=twist (-(-ζ)) x*(shiftedMinor b x:ℂ):=by
    rw [map_mul,Complex.conj_ofReal];change conj (char (-ζ) (total x))*_=char (-(-ζ)) (total x)*_;rw [char_conj]
  calc conj (shiftedPartition N ζ b)=shiftedPartition N (-ζ) b:=by
        unfold shiftedPartition;rw [map_mul,map_inv₀,map_natCast,←integral_conj]
        simp_rw [localConj]
       _=shiftedPartition N ζ b:=determinant_even_FI ζ b

theorem odd_derivative_even_function {f:ℝ→ℂ}(h:∀x,f (-x)=f x){d:ℕ}(odd:Odd d):
    iteratedDeriv d f 0=0:=by
  have e:=iteratedDeriv_comp_neg d f (0:ℝ)
  rw [show (fun x=>f (-x))=f from funext h,neg_zero,odd.neg_one_pow,neg_smul,one_smul] at e
  linear_combination (1/2:ℂ)*e

theorem odd_displacements_zero (N d:ℕ)(ζ:ℝ)(odd:Odd d):
    iteratedDeriv d (shiftedPartition N ζ) 0=0:=
  odd_derivative_even_function (determinant_even_b ζ) odd

theorem odd_FI_responses_zero (N d:ℕ)(b:ℝ)(odd:Odd d):
    iteratedDeriv d (fun ζ:ℝ=>shiftedPartition N ζ b) 0=0:=
  odd_derivative_even_function (fun z=>determinant_even_FI z b) odd

#print axioms real_biflavored_partition
#print axioms odd_FI_responses_zero
end AdS4CFT3.M2AllRankOrdered
