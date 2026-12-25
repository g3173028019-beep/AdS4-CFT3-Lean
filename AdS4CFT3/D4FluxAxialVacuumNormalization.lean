import AdS4CFT3.D4FluxSpinEightAxialWeyl

/-! # Fixing the absolute normalization of the Spin(8) axial Weyl denominator

For the vacuum the normalized four residues are 1, −6, 15, −10.
Compute the closed rational constants separately from the symbolic
polynomial identity to avoid searching over polynomial coefficients. -/
noncomputable section
namespace AdS4CFT3.D4FluxSpinEightAxialWeyl
open Polynomial (C X)
theorem vacuum_numerator:numerator vacuum=denominator := by
  have B (i:Fin 4):minor (exponents vacuum) i/768=(![1,-6,15,-10]:Fin 4→ℚ) i:=by fin_cases i <;>decide
  have V:exponents vacuum=(![6,4,2,0]:Fin 4→ℤ):=by funext i;fin_cases i <;>rfl
  rw [numerator,numeratorK,Fin.sum_univ_four];simp only [B,V]
  change C 1*(X^12+X^0)+C (-6)*(X^10+X^2)+C 15*(X^8+X^4)+C (-10)*(X^6+X^6)=(1-X^2)^6
  simp only [map_neg,map_one,show C (6:ℚ)=(6:P) by rfl,show C (15:ℚ)=(15:P) by rfl,
    show C (10:ℚ)=(10:P) by rfl];ring
theorem vacuum_character:character vacuum=1:=by
  apply Eq.symm;apply unique;simp [IsCharacter,vacuum_numerator]
end AdS4CFT3.D4FluxSpinEightAxialWeyl
#print axioms AdS4CFT3.D4FluxSpinEightAxialWeyl.vacuum_character
