import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorCommon
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm2
/-! One original physical denominator-clearing identity. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear0
open MellinOddKKThirdRadialPrimaryFactorCommon (common)
noncomputable section

def factor2 (A J:ℚ):ℚ:=3*(2*J+3)*(2*J+5)*(2*J+7)*(2*J+9)*(2*J+11)*(2*A+2*J-1)*(2*A+2*J+1)*(2*A+2*J+9)*(2*A+2*J+11)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)*(4*A+2*J+5)*(4*A+2*J+7)
set_option maxHeartbeats 3000000 in
theorem clear2 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKThirdRadialPrimaryFactorTerm2.term A J=MellinOddKKThirdRadialPrimaryFactorTerm2.num A J*factor2 A J:=by
  rw [MellinOddKKThirdRadialPrimaryFactorTerm2.exact hA hJ]
  have P:0<MellinOddKKThirdRadialPrimaryFactorTerm2.den A J:=by
    unfold MellinOddKKThirdRadialPrimaryFactorTerm2.den
    have A0:0<A:=by linarith
    have H1:0<2*A+2*J-1:=by linarith
    have H2:0<4*A+2*J-1:=by linarith
    positivity
  have E:common A J=MellinOddKKThirdRadialPrimaryFactorTerm2.den A J*factor2 A J:=by
    unfold common MellinOddKKThirdRadialPrimaryFactorTerm2.den factor2
    simp only [pow_two]
    rw [show (3072:ℚ)=1024*3 by norm_num]
    ac_rfl
  rw [E]
  let D:=MellinOddKKThirdRadialPrimaryFactorTerm2.den A J
  let N:=MellinOddKKThirdRadialPrimaryFactorTerm2.num A J
  let F:=factor2 A J
  change D*F*(N/D)=N*F
  rw [div_eq_mul_inv]
  calc
    _=N*F*(D*D⁻¹):=by ac_rfl
    _=_:=by rw [mul_inv_cancel₀ P.ne',mul_one]

end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear0
