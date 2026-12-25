import AdS4CFT3.M2DunklFiniteWeylTraceMoments
import AdS4CFT3.M2DunklFiniteBinomialWeights
/-! # First nonlinear cubic Ward relation in the normalized t_{a,b} basis
The coefficient of the leading ordered trace is 3b, not 3(a+b);
the single-trace quantum coefficient is σ₂ b(b−1)(b−2)/4.
The double-trace correction below is a Cauchy sum with its two
binomial factors and the inverse binomial multiplicity of the input.
The theorem covers arbitrary N and all nonlinear incoming b≥3. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {N:ℕ}

theorem normalized_physical_cubic_row (c:ℂ)(a b:ℕ)(P:Wave N)(sym:P.IsSymmetric):
    bracket (mixedTrace N c 3 0) (mixedTrace N c a (b+3)) P=
      (3*((b:ℂ)+3)) • mixedTrace N c (a+2) (b+2) P+
      (sigmaTwo c*(((b:ℂ)+3)*(b+2)*(b+1))/4) • mixedTrace N c a b P+
      ((3/2:ℂ)*sigmaThree c*((a+b+3).choose a:ℂ)⁻¹) • normalizedPair N c (a+b) a P:=by
  have source:mixedTrace N c a (b+3)=
      (((a+b+3).choose a:ℂ)⁻¹) • rawMixed N c (a+b+3) a:=by rw [mixedTrace,Nat.add_assoc]
  have leading:rawMixed N c (a+b+4) (a+2) P=
      ((a+b+4).choose (a+2):ℂ) • mixedTrace N c (a+2) (b+2) P:=by
    rw [true_trace_multiplicity,LinearMap.smul_apply,show a+b+4-(a+2)=b+2 by omega]
  have single:rawMixed N c (a+b) a P=((a+b).choose a:ℂ) • mixedTrace N c a b P:=by
    rw [true_trace_multiplicity,LinearMap.smul_apply,Nat.add_sub_cancel_left]
  rw [normalized_momentum,source,bracket_smul_right,LinearMap.smul_apply,
    actual_mixed_current_contacts c (a+b) a P sym,leading,single,physical_ordered_pair]
  simp only [smul_add,smul_smul,Nat.cast_add]
  have main:=cubic_leading_normalization a b
  have one:=cubic_single_normalization a b (sigmaTwo c)
  rw [←mul_assoc (((a+b+3).choose a:ℂ)⁻¹) _ ((a+b+4).choose (a+2):ℂ),
    ←mul_assoc (((a+b+3).choose a:ℂ)⁻¹) _ ((a+b).choose a:ℂ),main,one]
  congr 2;ring

#print axioms normalized_physical_cubic_row
end AdS4CFT3.M2DunklFinite
