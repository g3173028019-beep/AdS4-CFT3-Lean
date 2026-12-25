import AdS4CFT3.D4FluxActualCartanVectorTangentProjection
import AdS4CFT3.D4FluxActualCartanMonogenicHaarRank
import AdS4CFT3.D4FluxActualSpinVectorSlotCoordinates

/-! # True shifted full-Cartan monogenic vector-spinor source

The genuine eight null coframe slots remain actual
monogenic spinor polynomial fields. Giving each slot the
precisely shifted four-character produces an actual product
of independently counted ordinary monogenic spaces. The
real Cartesian write map is faithful and the full slot-wise
projection makes every true monogenic Cartesian vector an
element of this selected source. These are actual angular
coefficient fields, not weight-table placeholders.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanTransverseSource
open D4FluxActualCartanVectorTangentProjection (cartanSlotProject)
open D4FluxActualCartanVectorNullTangency (shiftedVector)
open D4FluxActualCartanSpinProjectionCartesian (cartanProject actual_cartan_project_MS actual_cartan_project_charged actual_cartan_project_fixed)
open D4FluxActualCartanOrdinaryFischerSpaces (monoCartan)
open D4FluxActualCartanMonogenicHaarRank (monoMultiplicity true_monogenic_rank)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots read_write write_read writeMono readMono mono_read_formula mono_write_formula)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

abbrev SlotCartanSource (b:Bool) (n:ℕ) (q:Fin 4→ℤ):=
  ∀i:Axis,monoCartan b n (shiftedVector q i)

def cartanSlotInclusion (b:Bool) (n:ℕ) (q:Fin 4→ℤ):SlotCartanSource b n q→ₗ[ℂ]MonoVector b n:=
  LinearMap.pi fun i=>(Submodule.inclusion (show monoCartan b n (shiftedVector q i)≤MS b n from inf_le_left)).comp (LinearMap.proj i)

def cartanSourceWrite (b:Bool) (n:ℕ) (q:Fin 4→ℤ):SlotCartanSource b n q→ₗ[ℂ]MonoVector b n:=
  (writeMono b n).comp (cartanSlotInclusion b n q)

theorem cartan_source_values (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (u:SlotCartanSource b n q):
    values b n (cartanSourceWrite b n q u)=writeSlots (fun i=>(u i).val):=by
  change values b n (writeMono b n (cartanSlotInclusion b n q u))=_
  rw [mono_write_formula] <;> rfl

theorem cartan_source_inj (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    Function.Injective (cartanSourceWrite b n q):=by
  intro u v E
  have W:=congrArg (values b n) E
  rw [cartan_source_values,cartan_source_values] at W
  have Z:=congrArg readSlots W
  rw [read_write,read_write] at Z
  funext i
  exact Subtype.ext (congrFun Z i)

def projectedCartanInput (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (w:MonoVector b n):SlotCartanSource b n q:=
  fun i=>⟨cartanProject (shiftedVector q i) ((readMono b n w i).val),
    actual_cartan_project_MS b n (shiftedVector q i) (readMono b n w i).2,
    actual_cartan_project_charged (shiftedVector q i) _⟩

theorem projected_cartan_values (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (w:MonoVector b n):
    values b n (cartanSourceWrite b n q (projectedCartanInput b n q w))=
      cartanSlotProject q (values b n w):=by
  rw [cartan_source_values,cartanSlotProject]
  congr 1

theorem cartan_source_fixed (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (u:SlotCartanSource b n q):
    cartanSlotProject q (values b n (cartanSourceWrite b n q u))=values b n (cartanSourceWrite b n q u):=by
  rw [cartan_source_values,cartanSlotProject,read_write]
  congr 1
  funext i
  exact actual_cartan_project_fixed (u i).2.2

theorem actual_cartan_source_rank (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (SlotCartanSource b n q)=∑i:Axis,monoMultiplicity (shiftedVector q i) n b:=by
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  exact true_monogenic_rank n b (shiftedVector q i)

end D4FluxActualCartanTransverseSource
#print axioms AdS4CFT3.D4FluxActualCartanTransverseSource.actual_cartan_source_rank
