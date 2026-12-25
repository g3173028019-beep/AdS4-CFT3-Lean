import AdS4CFT3.MellinOddKKContiguousTerminatingBeta
/-!
# Second contiguous difference of the actual terminating beta series

The physical third-lowest transfer uses the companion ladder raised
twice. Apply the exact first contiguous shift a second time with the
simultaneously shifted numerator and denominator parameters. This
preserves the degree-zero and degree-one clipped cases separately.
-/
namespace AdS4CFT3.MellinOddKKSecondContiguousBeta
open MellinOddKKContiguousTerminatingBeta (series shift)
noncomputable section

theorem zero (u b c f:ℚ):series u (b-2) c f 0=series u b c f 0:=by
  norm_num [series,MellinOddKKCompositionQuadrature.poch]

theorem one (u b c f:ℚ):series u (b-2) c f 1=series u b c f 1+2*u/(c*f):=by
  norm_num [series,Finset.sum_range_succ,MellinOddKKCompositionQuadrature.poch]
  ring

theorem exact (u b c f:ℚ) (n:ℕ):
    series u (b-2) c f (n+2)=series u b c f (n+2)+
      (2*((n+2:ℕ):ℚ)*u/(c*f))*series (u+1) b (c+1) (f+1) (n+1)+
      (((n+2:ℕ):ℚ)*((n+1:ℕ):ℚ)*u*(u+1)/(c*f*(c+1)*(f+1)))*
        series (u+2) b (c+2) (f+2) n:=by
  rw [show b-2=b-1-1 by ring,shift,shift u b c f (n+1),shift (u+1) b (c+1) (f+1) n]
  rw [show u+1+1=u+2 by ring,show c+1+1=c+2 by ring,show f+1+1=f+2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKSecondContiguousBeta
