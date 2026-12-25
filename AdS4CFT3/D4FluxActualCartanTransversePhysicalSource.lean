import AdS4CFT3.D4FluxActualCartanTransverseTangencyRank
import AdS4CFT3.D4FluxActualCartanVectorPlaneCharacter

/-! # Actual full Cartan transverse source equals the true real kernel sector

The projected null slot kernel counted by rank-nullity
is linearly equivalent to the actual original real
transverse monogenic kernel with its four genuine
independent vector-spinor rotation eigenconditions.
The maps are the true Cartesian/null vector read/write
and retain every original tangency equation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanTransversePhysicalSource
open D4FluxActualCartanTransverseTangencyRank (transverseCartanKernel cartanTangentMap transverseCartanMultiplicity true_transverse_cartan_rank)
open D4FluxActualCartanTransverseSource (SlotCartanSource cartanSourceWrite cartan_source_values cartan_source_inj)
open D4FluxActualCartanVectorPlaneCharacter (vectorCartanCharacter true_vector_Cartan_character)
open D4FluxActualCartanVectorNullTangency (shiftedVector)
open D4FluxActualCartanOrdinaryFischerSpaces (CartanCharge cartanField)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots read_write write_read readMono writeMono mono_read_formula)
open D4FluxActualTransverseRankFromScalarFischer (Kernel values tangentMap)
open D4FluxActualCartanCubicFischerRank (cubeCartan)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def actualCartanKernel (b:Bool) (n:ℕ) (q:Fin 4→ℤ):Submodule ℂ (Kernel b n) where
  carrier:={w|∀i:Axis,(readMono b n w.val i).val∈cartanField (shiftedVector q i)}
  zero_mem':=by intro i;rw [show (readMono b n (0:Kernel b n).val i).val=(0:F) by simp];exact (cartanField _).zero_mem
  add_mem':=by
    intro u v U V i
    have E:(readMono b n (u+v).val i).val=(readMono b n u.val i).val+(readMono b n v.val i).val:=by
      change (readMono b n (u.val+v.val) i).val=_
      rw [map_add]
      rfl
    rw [E]
    exact (cartanField _).add_mem (U i) (V i)
  smul_mem':=by
    intro a u U i
    have E:(readMono b n (a • u).val i).val=a • (readMono b n u.val i).val:=by
      change (readMono b n (a • u.val) i).val=_
      rw [map_smul]
      rfl
    rw [E]
    exact (cartanField _).smul_mem a (U i)

theorem geometric_kernel_mem (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (w:Kernel b n):
    w∈actualCartanKernel b n q↔vectorCartanCharacter q (values b n w.val):=by
  rw [true_vector_Cartan_character]
  constructor
  · intro H i
    rw [←mono_read_formula]
    exact H i
  · intro H i
    change CartanCharge (shiftedVector q i) (values b n (readMono b n w.val) i)
    rw [mono_read_formula]
    exact H i

def kernelWritten (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (u:transverseCartanKernel b n q):Kernel b n:=
  ⟨cartanSourceWrite b n q u.val,Subtype.ext (congrArg (fun z:cubeCartan b n q=>z.val) u.2)⟩

theorem kernelWritten_selected (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (u:transverseCartanKernel b n q):
    kernelWritten b n q u∈actualCartanKernel b n q:=by
  apply (geometric_kernel_mem b n q _).mpr
  apply (true_vector_Cartan_character q _).mpr
  intro i
  change CartanCharge (shiftedVector q i) (readSlots (values b n (cartanSourceWrite b n q u.val)) i)
  rw [cartan_source_values,read_write]
  exact (u.val i).2.2

def writePhysicalCartan (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    transverseCartanKernel b n q→ₗ[ℂ]actualCartanKernel b n q where
  toFun u:=⟨kernelWritten b n q u,kernelWritten_selected b n q u⟩
  map_add' u v:=Subtype.ext (Subtype.ext (map_add (cartanSourceWrite b n q) _ _))
  map_smul' a u:=Subtype.ext (Subtype.ext (map_smul (cartanSourceWrite b n q) _ _))

theorem writePhysicalCartan_inj (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    Function.Injective (writePhysicalCartan b n q):=by
  intro u v E
  have W:=congrArg (fun w:actualCartanKernel b n q=>w.val.val) E
  exact Subtype.ext (cartan_source_inj b n q W)

theorem writePhysicalCartan_surj (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    Function.Surjective (writePhysicalCartan b n q):=by
  intro w
  let u:SlotCartanSource b n q:=fun i=>⟨(readMono b n w.val.val i).val,(readMono b n w.val.val i).2,w.2 i⟩
  have W:cartanSourceWrite b n q u=w.val.val:=by
    funext i
    apply Subtype.ext
    have E:values b n (cartanSourceWrite b n q u)=values b n w.val.val:=by
      rw [cartan_source_values]
      change writeSlots (values b n (readMono b n w.val.val))=_
      rw [mono_read_formula,write_read]
    exact congrFun E i
  have E:u∈transverseCartanKernel b n q:=by
    apply Subtype.ext
    change tangency actual (values b n (cartanSourceWrite b n q u))=0
    rw [W]
    exact congrArg (fun z:D4FluxActualCubicSpinorRank.Cube b n=>z.val) w.val.2
  exact ⟨⟨u,E⟩,Subtype.ext (Subtype.ext W)⟩

def actual_cartan_transverse_equiv (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    transverseCartanKernel b n q≃ₗ[ℂ]actualCartanKernel b n q:=
  LinearEquiv.ofBijective (writePhysicalCartan b n q) ⟨writePhysicalCartan_inj b n q,writePhysicalCartan_surj b n q⟩

theorem actual_transverse_Cartan_rank (b:Bool) (n:ℕ) (hn:0<n) (q:Fin 4→ℤ):
    Module.finrank ℂ (actualCartanKernel b n q)=transverseCartanMultiplicity b n q:=by
  rw [←(actual_cartan_transverse_equiv b n q).finrank_eq,true_transverse_cartan_rank b n hn q]

end D4FluxActualCartanTransversePhysicalSource
#print axioms AdS4CFT3.D4FluxActualCartanTransversePhysicalSource.actual_transverse_Cartan_rank
