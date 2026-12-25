import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorCommon
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm7
/-! One original physical denominator-clearing identity. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear4
open MellinOddKKThirdRadialPrimaryFactorCommon (common)
noncomputable section

def factor7 (A J:ℚ):ℚ:=64*A*(A+1)*(A+2)*(2*J+3)*(2*J+5)*(2*A+2*J-1)*(2*A+2*J+1)*(2*A+2*J+3)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)*(4*A+2*J+5)*(4*A+2*J+7)
set_option maxHeartbeats 3000000 in
theorem clear7 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKThirdRadialPrimaryFactorTerm7.term A J=MellinOddKKThirdRadialPrimaryFactorTerm7.num A J*factor7 A J:=by
  rw [MellinOddKKThirdRadialPrimaryFactorTerm7.exact hA hJ]
  have P:0<MellinOddKKThirdRadialPrimaryFactorTerm7.den A J:=by
    unfold MellinOddKKThirdRadialPrimaryFactorTerm7.den
    have A0:0<A:=by linarith
    have H1:0<2*A+2*J-1:=by linarith
    have H2:0<4*A+2*J-1:=by linarith
    positivity
  have E:common A J=MellinOddKKThirdRadialPrimaryFactorTerm7.den A J*factor7 A J:=by
    unfold common MellinOddKKThirdRadialPrimaryFactorTerm7.den factor7
    simp only [pow_two]
    rw [show (3072:ℚ)=48*64 by norm_num]
    ac_rfl
  rw [E]
  let D:=MellinOddKKThirdRadialPrimaryFactorTerm7.den A J
  let N:=MellinOddKKThirdRadialPrimaryFactorTerm7.num A J
  let F:=factor7 A J
  change D*F*(N/D)=N*F
  rw [div_eq_mul_inv]
  calc
    _=N*F*(D*D⁻¹):=by ac_rfl
    _=_:=by rw [mul_inv_cancel₀ P.ne',mul_one]
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear4
