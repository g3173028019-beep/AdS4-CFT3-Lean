import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorCommon
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm1
/-! One original physical denominator-clearing identity. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear0
open MellinOddKKThirdRadialPrimaryFactorCommon (common)
noncomputable section

def factor1 (A J:ℚ):ℚ:=3*(2*J+3)*(2*J+5)*(2*J+7)*(2*J+9)*(2*J+11)*(2*A+2*J-1)*(2*A+2*J+11)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)*(4*A+2*J+5)*(4*A+2*J+7)
set_option maxHeartbeats 3000000 in
theorem clear1 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKThirdRadialPrimaryFactorTerm1.term A J=MellinOddKKThirdRadialPrimaryFactorTerm1.num A J*factor1 A J:=by
  rw [MellinOddKKThirdRadialPrimaryFactorTerm1.exact hA hJ]
  have P:0<MellinOddKKThirdRadialPrimaryFactorTerm1.den A J:=by
    unfold MellinOddKKThirdRadialPrimaryFactorTerm1.den
    have A0:0<A:=by linarith
    have H1:0<2*A+2*J-1:=by linarith
    have H2:0<4*A+2*J-1:=by linarith
    positivity
  have E:common A J=MellinOddKKThirdRadialPrimaryFactorTerm1.den A J*factor1 A J:=by
    unfold common MellinOddKKThirdRadialPrimaryFactorTerm1.den factor1
    simp only [pow_two]
    rw [show (3072:ℚ)=1024*3 by norm_num]
    ac_rfl
  rw [E]
  let D:=MellinOddKKThirdRadialPrimaryFactorTerm1.den A J
  let N:=MellinOddKKThirdRadialPrimaryFactorTerm1.num A J
  let F:=factor1 A J
  change D*F*(N/D)=N*F
  rw [div_eq_mul_inv]
  calc
    _=N*F*(D*D⁻¹):=by ac_rfl
    _=_:=by rw [mul_inv_cancel₀ P.ne',mul_one]

end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear0
