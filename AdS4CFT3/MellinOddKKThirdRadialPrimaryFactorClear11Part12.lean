import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorCommon
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm12
/-! One original physical denominator-clearing identity. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear11
open MellinOddKKThirdRadialPrimaryFactorCommon (common)
noncomputable section

def factor12 (A J:ℚ):ℚ:=96*(A+2)*(2*J+5)*(2*J+11)*(2*A+2*J-1)*(2*A+2*J+1)*(2*A+2*J+3)*(2*A+2*J+9)*(2*A+2*J+11)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)
set_option maxHeartbeats 3000000 in
theorem clear12 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKThirdRadialPrimaryFactorTerm12.term A J=MellinOddKKThirdRadialPrimaryFactorTerm12.num A J*factor12 A J:=by
  rw [MellinOddKKThirdRadialPrimaryFactorTerm12.exact hA hJ]
  have P:0<MellinOddKKThirdRadialPrimaryFactorTerm12.den A J:=by
    unfold MellinOddKKThirdRadialPrimaryFactorTerm12.den
    have A0:0<A:=by linarith
    have H1:0<2*A+2*J-1:=by linarith
    have H2:0<4*A+2*J-1:=by linarith
    positivity
  have E:common A J=MellinOddKKThirdRadialPrimaryFactorTerm12.den A J*factor12 A J:=by
    unfold common MellinOddKKThirdRadialPrimaryFactorTerm12.den factor12
    simp only [pow_two]
    rw [show (3072:ℚ)=32*96 by norm_num]
    ac_rfl
  rw [E]
  let D:=MellinOddKKThirdRadialPrimaryFactorTerm12.den A J
  let N:=MellinOddKKThirdRadialPrimaryFactorTerm12.num A J
  let F:=factor12 A J
  change D*F*(N/D)=N*F
  rw [div_eq_mul_inv]
  calc
    _=N*F*(D*D⁻¹):=by ac_rfl
    _=_:=by rw [mul_inv_cancel₀ P.ne',mul_one]
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorClear11
