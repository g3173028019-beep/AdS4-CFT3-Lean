import AdS4CFT3.D4FluxElevenDimensionalKKFields
import AdS4CFT3.D4FluxAxialWeylKernel

/-! # Regularized Spin(8) Weyl character on the M-theory circle

After the standard D₄ triality that interchanges 8_v and 8_s, the Hopf
cocharacter is twice one orthogonal coordinate. Three other torus angles
are zero; division of two *values* of the ordinary Weyl determinant
would silently be 0/0. In the cosine rows the regularized coefficients at
t+t⁻¹=2 are respectively 2, m², m²(m²-1)/12. We compute those jets
from the Chebyshev recurrence, evaluate all 3×3 minors, and obtain a
polynomial identity with denominator (1-X²)^6, including its exact scalar.
The sine alternant vanishes at this specialization. The standard Weyl
character formula in this axial limit is the representation-theory input in
`IsCharacter`; subsequent quotient, coefficients and orbifold operations
are exact algebraic consequences, not a character fit. -/
noncomputable section
namespace AdS4CFT3.D4FluxSpinEightAxialWeyl
open Polynomial (C X)
open D4FluxElevenDimensionalKKFields (Label chargeBound)
/-- Doubled shifted orthogonal weights after triality a↔d. The fourth is
oriented: it may be negative, but cosine is even. -/
def exponents (w:Label):Fin 4→ℤ:=![chargeBound w+6,2*w.b+w.c+w.a+4,w.c+w.a+2,w.a-w.c]
def numerator (w:Label):P:=numeratorK (exponents w)
def vacuum:Label:=⟨0,0,0,0⟩
/-- The standard D₄ character identity acts on the triality-transformed
exponent list; no reducible representation enters these identities. -/
def IsCharacter (w:Label) (W:P):Prop:=IsCharacterK (exponents w) W
def character (w:Label):P:=characterK (exponents w)
theorem unique {w:Label} {W:P} (H:IsCharacter w W):W=character w:=uniqueK H
theorem complete {w:Label} {W:P} (H:IsCharacter w W):
    IsCharacter w (character w) ∧∀Q:P,IsCharacter w Q ↔Q=character w:=completeK H
def multiplicity (w:Label) (q:ℤ):ℚ:=if 0≤q+chargeBound w then (character w).coeff (q+chargeBound w).toNat else 0
theorem read_character {w:Label} {W:P} (H:IsCharacter w W) (q:ℤ):
    multiplicity w q=(if 0≤q+chargeBound w then W.coeff (q+chargeBound w).toNat else 0):=
  congrArg (fun V:P=>if 0≤q+chargeBound w then V.coeff (q+chargeBound w).toNat else 0) (unique H).symm
end AdS4CFT3.D4FluxSpinEightAxialWeyl
#print axioms AdS4CFT3.D4FluxSpinEightAxialWeyl.complete
