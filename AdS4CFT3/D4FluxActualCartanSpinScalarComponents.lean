import AdS4CFT3.D4FluxActualCartanOrdinaryFischerSpaces
import AdS4CFT3.D4FluxActualCartanScalarHarmonicRank

/-! # Spin Cartan characters are shifted true scalar orbital characters

A four-weight spinor coefficient carries twice its scalar
orbital imbalance plus the actual odd Fock bit weight in each
plane. Hence a nonzero true spin field must have all four
doubled charges odd. For odd q, the original null Fock
component s has unique scalar weight (q-w_s)/2. This exact
coefficient relation, not a representation branching
assumption, determines the refined ordinary harmonic sectors.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanSpinScalarComponents
open D4FluxActualCartanOrdinaryFischerSpaces (cartanField coefficient_mem harmonicCartan)
open D4FluxActualSpinPlanePolynomialCharge (TorusCharged totalPlane2 planeMonWeight)
open D4FluxActualFockPlaneSpinTurn (spinPlaneWeight_sign)
open D4FluxActualFockPlaneWeights (spinPlaneWeight2)
open D4FluxActualNullScalarCartanProjection (ScalarWeightSupport orbitWeight)
open D4FluxActualSpinNullCharacter (toNull cartEquiv)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def allOdd (q:Fin 4→ℤ):Prop:=∀a:Fin 4,q a%2=1
instance (q:Fin 4→ℤ):Decidable (allOdd q):=inferInstanceAs (Decidable (∀a:Fin 4,q a%2=1))

theorem actual_spin_weight_odd (c:Bool) (s:Ket) (e:Axis→₀ℕ) (a:Fin 4):
    totalPlane2 a c s e%2=1:=by
  unfold totalPlane2
  rcases spinPlaneWeight_sign c s a with E|E <;>rw [E] <;>omega

theorem actual_nonzero_cartan_odd {f:F} {q:Fin 4→ℤ} (H:TorusCharged q f) (N:f≠0):
    allOdd q:=by
  intro a
  have E:∃(c:Bool)(s:Ket)(e:Axis→₀ℕ),(f c s).coeff e≠0:=by
    by_contra Z
    push_neg at Z
    apply N
    funext c s
    ext e
    simpa using Z c s e
  obtain ⟨c,s,e,W⟩:=E
  rw [←H a c s e W]
  exact actual_spin_weight_odd c s e a

def shiftedOrbit (q:Fin 4→ℤ) (c:Bool) (s:Ket):Fin 4→ℤ:=
  fun a=>(q a-spinPlaneWeight2 c s a)/2

theorem doubled_shift (q:Fin 4→ℤ) (H:allOdd q) (c:Bool) (s:Ket) (a:Fin 4):
    2*shiftedOrbit q c s a+spinPlaneWeight2 c s a=q a:=by
  have A:=H a
  unfold shiftedOrbit
  rcases spinPlaneWeight_sign c s a with E|E <;>rw [E] <;>omega

theorem shifted_components (q:Fin 4→ℤ) (H:allOdd q) (f:F):
    TorusCharged q f↔∀c:Bool,∀s:Ket,ScalarWeightSupport (shiftedOrbit q c s) (f c s):=by
  constructor
  · intro E c s e N
    funext a
    have U:=E a c s e N
    have W:=doubled_shift q H c s a
    unfold totalPlane2 at U
    change planeMonWeight a e=shiftedOrbit q c s a
    omega
  · intro E a c s e N
    have U:=congrFun (E c s e N) a
    change planeMonWeight a e=shiftedOrbit q c s a at U
    rw [totalPlane2,U,doubled_shift q H c s a]

theorem actual_cartan_even_zero {q:Fin 4→ℤ} {f:F} (H:f∈cartanField q) (N:¬allOdd q):
    f=0:=by
  have W:TorusCharged q (toNull f):=(coefficient_mem q f).mp H
  have E:toNull f=0:=by
    by_contra Z
    exact N (actual_nonzero_cartan_odd W Z)
  apply cartEquiv.symm.injective
  change toNull f=cartEquiv.symm 0
  rw [E,map_zero]

theorem actual_even_harmonic_zero (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (N:¬allOdd q):
    harmonicCartan b n q=⊥:=by
  apply le_antisymm _ bot_le
  intro f H
  exact actual_cartan_even_zero H.2 N

end D4FluxActualCartanSpinScalarComponents
#print axioms AdS4CFT3.D4FluxActualCartanSpinScalarComponents.shifted_components
