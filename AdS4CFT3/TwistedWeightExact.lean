import AdS4CFT3.TwistedWeightTriangle
import AdS4CFT3.TwistedWeightDiagonal
/-! # The complete finite genus-three ABJM weight on the regular trial
This is the complex genus-three universal-twist expression in BHR (9):
four equal fugacities i, integer fluxes −1 and k=1. The pairs of equal
square roots in the two chiral products have been multiplied. The prefactor
i^(2N²)=(-1)^(N²) and the ordinary Jacobian are present. No summation over
vacua or finite-rank root assertion is implicit. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Finset AlgebraicBethe
def universalWeight (N:ℕ):ℂ:=(-1:ℂ)^(N^2)*((ordinaryJ N 1).det*
    ((∏i∈range N,∏j∈range N,(openX false N j-I*openX true N i)*(openX true N i-I*openX false N j))/
    ((∏i∈range N,(openX true N i*openX false N i)^N)*(∏i∈range N,∏j∈range N,vectorFac N i j))))^2
theorem weight_as_product (N:ℕ):universalWeight N=(-1:ℂ)^(N^2)*((ordinaryJ N 1).det*
    (∏i∈range N,∏j∈range N,matterFac N i j/vectorFac N i j))^2:=by
  unfold universalWeight matterFac
  simp only [prod_div_distrib,prod_const,card_range]
  rw [div_mul_eq_div_div]
private theorem product_nz (N:ℕ): (∏i∈range N,∏j∈range N,matterFac N i j/vectorFac N i j)≠0:=by
  apply prod_ne_zero_iff.mpr;intro i hi;apply prod_ne_zero_iff.mpr;intro j hj
  obtain ⟨m,v⟩:=factors_nonzero (mem_range.mp hi) (mem_range.mp hj);exact div_ne_zero m v
theorem ordinary_norm_ne_zero (N:ℕ):‖(ordinaryJ N 1).det‖≠0:=by
  rw [physical_det_norm,Nat.cast_one];exact norm_ne_zero_iff.mpr (trial_det_ne_zero N 1 one_ne_zero)
theorem full_weight_regular (N:ℕ):universalWeight N≠0:=by
  rw [weight_as_product];apply mul_ne_zero (pow_ne_zero _ (by norm_num));apply pow_ne_zero;exact mul_ne_zero (norm_ne_zero_iff.mp (ordinary_norm_ne_zero N)) (product_nz N)
theorem log_weight (N:ℕ):
    Real.log ‖universalWeight N‖=2*(Real.log ‖(ordinaryJ N 1).det‖+Real.log ((N:ℝ)+1)+
      (4*openPairs symSpacing (-(Real.pi/2)) (Real.pi/2) N-2*openPairs (2*symSpacing) Real.pi Real.pi N)):=by
  have qnz (i:ℕ)(hi:i∈range N)(j:ℕ)(hj:j∈range N):‖matterFac N i j/vectorFac N i j‖≠0:=by
    obtain ⟨m,v⟩:=factors_nonzero (mem_range.mp hi) (mem_range.mp hj);exact norm_ne_zero_iff.mpr (div_ne_zero m v)
  have Q:=fun i hi=>Finset.prod_ne_zero_iff.mpr (qnz i hi)
  have logs:Real.log ‖∏i∈range N,∏j∈range N,matterFac N i j/vectorFac N i j‖=∑i∈range N,∑j∈range N,logFac N i j:=by
    simp_rw [norm_prod];rw [Real.log_prod Q]
    apply sum_congr rfl;intro i hi;rw [Real.log_prod (qnz i hi)]
    apply sum_congr rfl;intro j hj;obtain ⟨m,v⟩:=factors_nonzero (mem_range.mp hi) (mem_range.mp hj)
    rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr m) (norm_ne_zero_iff.mpr v)];rfl
  rw [weight_as_product,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow,Real.log_pow,norm_mul,
    Real.log_mul (ordinary_norm_ne_zero N) (norm_ne_zero_iff.mpr (product_nz N)),logs,square_split,cyclotomic_diagonal]
  have T:=triangle_congr (N:=N) (fun i hi j hj h=>log_pair hi hj h)
  rw [T,triangle_linear];unfold openPairs;push_cast;ring
#print axioms log_weight
end AdS4CFT3.Twisted.RadialBethe
