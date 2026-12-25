import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Pointwise exact compact-to-physical small-hair weighted bound algebra.
The quartic force is written literally here, without importing
the full physical response calculus. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous

def compactToPhysicalSmallHairEnvelope (h δ:ℝ):ℝ:=5*δ+2*h*δ^3

theorem compact_small_hair_envelope_nonneg {h δ:ℝ} (hp:0≤h) (dp:0≤δ):
    0≤compactToPhysicalSmallHairEnvelope h δ:=by unfold compactToPhysicalSmallHairEnvelope;positivity

theorem compact_weighted_bound_algebra
    {R r u m φ pu p h δ:ℝ} (hp:0≤h) (dp:0≤δ)
    (RL:1/2≤R) (RH:R≤2) (rr:R<r) (u0:0<u) (u1:u≤1)
    (eqs:Real.sqrt u=R/r) (pEq:r^2*p= -2*R*Real.sqrt u*pu)
    (mass:|Real.sqrt u*m|≤δ) (value:|φ/Real.sqrt u|≤δ) (grad:|Real.sqrt u*pu|≤δ):
    |m/r|≤compactToPhysicalSmallHairEnvelope h δ∧
      |φ|≤compactToPhysicalSmallHairEnvelope h δ∧
      |r^2*p|≤compactToPhysicalSmallHairEnvelope h δ∧
      |r*(-(9/4)*φ+h*φ^3)|≤compactToPhysicalSmallHairEnvelope h δ:=by
  have Rp:0<R:=by linarith
  have rp:=Rp.trans rr
  have sp:0<Real.sqrt u:=Real.sqrt_pos.mpr u0
  have s1:Real.sqrt u≤1:=by simpa using Real.sqrt_le_sqrt u1
  have exp0:0≤2*h*δ^3:=by positivity
  have dφ:|φ|≤δ:=by
    rw [abs_div,abs_of_pos sp,(div_le_iff₀ sp)] at value
    exact value.trans (mul_le_of_le_one_right dp s1)
  have mBound:|m/r|≤2*δ:=by
    have E:m/r=(Real.sqrt u*m)/R:=by rw [eqs];field_simp [rp.ne',Rp.ne'] <;> ring
    rw [E,abs_div,abs_of_pos Rp]
    apply (div_le_iff₀ Rp).mpr
    exact mass.trans (by nlinarith only [RL,dp,mul_nonneg dp (show 0≤R-1/2 by linarith)])
  have gBound:|r^2*p|≤4*δ:=by
    rw [pEq,show -2*R*Real.sqrt u*pu=(-2*R)*(Real.sqrt u*pu) by ring,abs_mul,
      abs_of_nonpos (show -2*R≤0 by linarith)]
    apply (mul_le_mul_of_nonneg_left grad (show 0≤-(-2*R) by linarith)).trans
    nlinarith only [RH,dp,mul_nonneg dp (show 0≤2-R by linarith)]
  have Q:|-(9/4:ℝ)+h*φ^2|≤9/4+h*δ^2:=by
    have le:φ^2≤δ^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) dp).mpr dφ
    calc
      |-(9/4:ℝ)+h*φ^2|≤|-(9/4:ℝ)|+|h*φ^2|:=abs_add_le _ _
      _=9/4+h*φ^2:=by rw [abs_of_neg (by norm_num: -(9/4:ℝ)<0),abs_of_nonneg (by positivity)];ring
      _≤9/4+h*δ^2:=add_le_add le_rfl (mul_le_mul_of_nonneg_left le hp)
  have fBound:|r*(-(9/4)*φ+h*φ^3)|≤(9/2)*δ+2*h*δ^3:=by
    have E:r*(-(9/4)*φ+h*φ^3)=R*(φ/Real.sqrt u)*(-(9/4)+h*φ^2):=by
      rw [eqs];field_simp [rp.ne',Rp.ne'] <;> ring
    rw [E,abs_mul,abs_mul,abs_of_pos Rp]
    have A:R*|φ/Real.sqrt u|≤2*δ:=mul_le_mul RH value (abs_nonneg _) (by norm_num)
    calc
      R * |φ/Real.sqrt u| * |-(9/4:ℝ)+h*φ^2|≤
          (2*δ)*(9/4+h*δ^2):=mul_le_mul A Q (abs_nonneg _) (by positivity)
      _=(9/2)*δ+2*h*δ^3:=by ring
  unfold compactToPhysicalSmallHairEnvelope
  exact ⟨mBound.trans (by linarith),dφ.trans (by linarith),gBound.trans (by linarith),fBound.trans (by linarith)⟩

#print axioms compact_weighted_bound_algebra
end AdS4CFT3.Scalar.Thermal.Homogeneous
