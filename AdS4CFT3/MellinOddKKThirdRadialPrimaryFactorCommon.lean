import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactor
/-! Common positive finite denominator of the dimensionless third-inward residue. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorCommon
noncomputable section
def common (A J:ℚ):ℚ:=3072*A*(A+1)*(A+2)*(2*J+3)*(2*J+5)*(2*J+7)*(2*J+9)*(2*J+11)*(2*A+2*J-1)*(2*A+2*J+1)^2*(2*A+2*J+3)^2*(2*A+2*J+5)*(2*A+2*J+7)*(2*A+2*J+9)*(2*A+2*J+11)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)*(4*A+2*J+5)*(4*A+2*J+7)
theorem positive {A J:ℚ} (hA:5/2<A) (hJ:0≤J):0<common A J:=by
  have A0:0<A:=by linarith
  have H1:0<2*A+2*J-1:=by linarith
  have H2:0<4*A+2*J-1:=by linarith
  unfold common
  positivity
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorCommon
