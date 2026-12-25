import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Freund–Rubin shifts before absolute values and multiplet shortening

The internal round Dirac eigenvalues have dimensionless radius-R values
±(r+7/2). For an external gravitino R M_RS = R D₇+7/2 and the energy
convention uses 2 μL = R M_RS−2. For the ordinary internal-spinor
trace family 2 Mχ L = R D₇−9/2. Keep the orientation signs until both
shifts have been applied. Source: Nilsson–Padellaro–Pope, Tables 1–2. -/
namespace AdS4CFT3.D4FluxFreundRubinSpinorMassOperators
def signed (r:ℕ) (p:Bool):ℚ:=if p then (r:ℚ)+7/2 else -((r:ℚ)+7/2)
def rawRS (r:ℕ) (p:Bool):ℚ:=if p then (r:ℚ)+7 else -(r:ℚ)
def rsMass (r:ℕ) (p:Bool):ℚ:=if p then ((r:ℚ)+5)/2 else -((r:ℚ)+2)/2
def chiMass (r:ℕ) (p:Bool):ℚ:=if p then ((r:ℚ)-1)/2 else -((r:ℚ)+8)/2
def energy (mass:ℚ):ℚ:=3/2+|mass|
theorem coefficients (r:ℕ) (p:Bool):
    signed r p+7/2=rawRS r p ∧(rawRS r p-2)/2=rsMass r p ∧
    (signed r p-9/2)/2=chiMass r p :=by
  cases p <;>dsimp [signed,rawRS,rsMass,chiMass] <;>exact ⟨by ring,by ring,by ring⟩
theorem raw_zero (r:ℕ) (p:Bool):rawRS r p=0 ↔r=0 ∧p=false :=by
  cases p
  · simp [rawRS]
  · have A:(r:ℚ)+7≠0:=by positivity
    simp [rawRS,A]
theorem massless_dirac (r:ℕ) (p:Bool):chiMass r p=0 ↔r=1 ∧p=true :=by
  cases p
  · have A:chiMass r false<0:=by
      change -((r:ℚ)+8)/2<0
      have H:0≤(r:ℚ):=by positivity
      linarith
    simp [A.ne]
  · simp [chiMass,sub_eq_zero]
end AdS4CFT3.D4FluxFreundRubinSpinorMassOperators
#print axioms AdS4CFT3.D4FluxFreundRubinSpinorMassOperators.coefficients
