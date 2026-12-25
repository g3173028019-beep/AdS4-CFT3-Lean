import AdS4CFT3.D4FluxFreundRubinSpinorMassOperators
import AdS4CFT3.D4FluxElevenDimensionalKKFields

/-! # Match the four signed ordinary spinor reduction families to OSp(8|4) levels -/
namespace AdS4CFT3.D4FluxFreundRubinSpinorMassOperators
open D4FluxElevenDimensionalKKFields (table allowed)
theorem shifts:(table 1).energyShift=5 ∧(table 2).energyShift=7 ∧
    (table 6).energyShift=3 ∧(table 9).energyShift=9:=by decide
theorem starts:(table 1).start=0 ∧(table 2).start=1 ∧
    (table 6).start=0 ∧(table 9).start=2:=by decide
theorem gravitino (r:ℕ):
    energy (rsMass r false)=D4FluxElevenDimensionalKKFields.energy r (table 1) ∧
    energy (rsMass r true)=D4FluxElevenDimensionalKKFields.energy (r+1) (table 2) ∧
    allowed r (table 1) ∧ allowed (r+1) (table 2) :=by
  have A:((r:ℚ)+2)/2≥0:=by positivity
  have B:((r:ℚ)+5)/2≥0:=by positivity
  simp only [D4FluxElevenDimensionalKKFields.energy,allowed,shifts.1,shifts.2.1,starts.1,starts.2.1]
  change 3/2+abs (-((r:ℚ)+2)/2)=((r:ℚ)+5)/2 ∧ 3/2+abs (((r:ℚ)+5)/2)=(((r+1:ℕ):ℚ)+7)/2 ∧ 0≤r ∧1≤r+1
  rw [neg_div,abs_neg,abs_of_nonneg A,abs_of_nonneg B];push_cast
  exact ⟨by ring,by ring,Nat.zero_le _,by omega⟩
theorem trace_spinor (r:ℕ):
    energy (chiMass (r+1) true)=D4FluxElevenDimensionalKKFields.energy r (table 6) ∧
    energy (chiMass r false)=D4FluxElevenDimensionalKKFields.energy (r+2) (table 9) ∧
    allowed r (table 6) ∧ allowed (r+2) (table 9) :=by
  have a:chiMass (r+1) true=(r:ℚ)/2:=by simp [chiMass]
  have b:chiMass r false= -(((r:ℚ)+8)/2):=by simp [chiMass,neg_div]
  have A:0≤(r:ℚ)/2:=by positivity
  have B:0≤((r:ℚ)+8)/2:=by positivity
  simp only [D4FluxElevenDimensionalKKFields.energy,allowed,shifts.2.2.1,shifts.2.2.2,starts.2.2.1,starts.2.2.2]
  rw [a,b];change 3/2+abs ((r:ℚ)/2)=((r:ℚ)+3)/2 ∧ 3/2+abs (-(((r:ℚ)+8)/2))=(((r+2:ℕ):ℚ)+9)/2 ∧ 0≤r ∧2≤r+2
  rw [abs_neg,abs_of_nonneg A,abs_of_nonneg B];push_cast
  exact ⟨by ring,by ring,Nat.zero_le _,by omega⟩
end AdS4CFT3.D4FluxFreundRubinSpinorMassOperators
#print axioms AdS4CFT3.D4FluxFreundRubinSpinorMassOperators.gravitino
