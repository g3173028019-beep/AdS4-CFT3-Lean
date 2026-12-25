import AdS4CFT3.D4FluxActualSpinPlaneDiracGeometry
import AdS4CFT3.D4FluxActualOrdinaryRankFromScalarFischer

/-! # True Cartan-refined homogeneous ordinary spinor spaces

The simultaneous independent geometric plane eigenconditions
define an actual linear subspace of Cartesian spin polynomials.
The genuine Dirac and normal slash preserve precisely these
conditions; hence the usual real homogeneous harmonic Fischer
maps restrict to the actual four-weight sectors without an
assumed representation decomposition.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanOrdinaryFischerSpaces
open D4FluxActualSpinPlaneCoefficientAction (planeAction exact_torus_character)
open D4FluxActualSpinPlaneDiracGeometry (true_cartesian_torus_D true_cartesian_torus_slash)
open D4FluxActualSpinPlanePolynomialCharge (TorusCharged)
open D4FluxActualFockPlaneSpinTurn (halfPhase)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualSpinNullCharacter (toNull)
open D4FluxActualOrdinaryRankFromScalarFischer (MS lowerMap upperMap lower_in_MS upper_in_MS pair_in_HS)
open D4FluxActualHarmonicSpinorFiniteSpace (HS)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D slash)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def CartanCharge (q:Fin 4→ℤ) (f:F):Prop:=
  ∀a:Fin 4,∀t:ℝ,planeAction a t f=halfPhase (q a) t • f

theorem planeAction_add (a:Fin 4) (t:ℝ) (u v:F):
    planeAction a t (u+v)=planeAction a t u+planeAction a t v:=by
  funext c s
  change _ • planePoly a t (u c s+v c s)=_
  rw [map_add,smul_add]
  rfl

theorem planeAction_smul (a:Fin 4) (t:ℝ) (r:ℂ) (u:F):
    planeAction a t (r • u)=r • planeAction a t u:=by
  funext c s
  change _ • planePoly a t (r • u c s)=_
  rw [map_smul,smul_comm]
  rfl

theorem CartanCharge_add {q:Fin 4→ℤ} {u v:F} (hu:CartanCharge q u) (hv:CartanCharge q v):
    CartanCharge q (u+v):=by
  intro a t
  rw [planeAction_add,hu a t,hv a t,smul_add]

theorem CartanCharge_smul {q:Fin 4→ℤ} {u:F} (hu:CartanCharge q u) (r:ℂ):
    CartanCharge q (r • u):=by
  intro a t
  rw [planeAction_smul,hu a t,smul_comm]

def cartanField (q:Fin 4→ℤ):Submodule ℂ F where
  carrier:={f|CartanCharge q f}
  zero_mem':=by intro a t;funext c s;simp [planeAction]
  add_mem':=CartanCharge_add
  smul_mem' r f H:=CartanCharge_smul H r

theorem coefficient_mem (q:Fin 4→ℤ) (f:F):
    f∈cartanField q↔TorusCharged q (toNull f):=
  (exact_torus_character q f).symm

theorem cartan_dirac {q:Fin 4→ℤ} {f:F} (h:f∈cartanField q):D actual f∈cartanField q:=
  true_cartesian_torus_D h

theorem cartan_slash {q:Fin 4→ℤ} {f:F} (h:f∈cartanField q):slash actual f∈cartanField q:=
  true_cartesian_torus_slash h

def harmonicCartan (b:Bool) (n:ℕ) (q:Fin 4→ℤ):Submodule ℂ F:=HS b n⊓cartanField q

def monoCartan (b:Bool) (n:ℕ) (q:Fin 4→ℤ):Submodule ℂ F:=MS b n⊓cartanField q

instance harmonicCartan_finite (b:Bool) (n:ℕ) (q:Fin 4→ℤ):FiniteDimensional ℂ (harmonicCartan b n q):=
  Submodule.finiteDimensional_of_le (show harmonicCartan b n q≤HS b n from inf_le_left)

instance monoCartan_finite (b:Bool) (n:ℕ) (q:Fin 4→ℤ):FiniteDimensional ℂ (monoCartan b n q):=
  Submodule.finiteDimensional_of_le (show monoCartan b n q≤MS b n from inf_le_left)

theorem lower_cartan {q:Fin 4→ℤ} {f:F} (H:f∈cartanField q) (n:ℕ):
    lowerMap n f∈cartanField q:=by
  change (8+2*(n:ℂ))⁻¹ • D actual f∈cartanField q
  exact (cartanField q).smul_mem _ (cartan_dirac H)

theorem upper_cartan {q:Fin 4→ℤ} {f:F} (H:f∈cartanField q) (n:ℕ):
    upperMap n f∈cartanField q:=by
  change f-slash actual (lowerMap n f)∈cartanField q
  exact (cartanField q).sub_mem H (cartan_slash (lower_cartan H n))

def splitCartanMap (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    harmonicCartan b (n+1) q→ₗ[ℂ](monoCartan b (n+1) q×monoCartan (!b) n q) where
  toFun f:=⟨⟨upperMap n f.val,upper_in_MS b n ⟨f.val,f.2.1⟩,upper_cartan f.2.2 n⟩,
             ⟨lowerMap n f.val,lower_in_MS b n ⟨f.val,f.2.1⟩,lower_cartan f.2.2 n⟩⟩
  map_add' f g:=Prod.ext (Subtype.ext (map_add (upperMap n) _ _)) (Subtype.ext (map_add (lowerMap n) _ _))
  map_smul' a f:=Prod.ext (Subtype.ext (map_smul (upperMap n) _ _)) (Subtype.ext (map_smul (lowerMap n) _ _))

end D4FluxActualCartanOrdinaryFischerSpaces
#print axioms AdS4CFT3.D4FluxActualCartanOrdinaryFischerSpaces.splitCartanMap
