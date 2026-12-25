import AdS4CFT3.D4FluxActualTransverseKernelReflection
import AdS4CFT3.D4FluxActualHighestSpinHaarEquivalence

/-! # Actual transverse full-charge source and its opposite-charge Haar image

Select a full integer total Hopf charge in the genuine geometric
transverse coefficient kernel, using the actual vector slot read
and Fock weight. The true geometric reflection restricts to a
linear equivalence of these subspaces at q and −q. It thereby
identifies the precise complementary minimum-charge transverse
edge and its actual two signed physical Haar images with the
independently derived maximal-charge kernel, and provides full
opposite-charge rank symmetry before lens quotienting.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTransverseFullChargeReflection
open D4FluxActualTransverseSpinOppositeCharge (kernelReflect kernel_reflect_values kernel_reflect_twice)
open D4FluxActualCartesianVectorSpinReflection (actual_vector_charge_reverse mono_involution)
open D4FluxActualHighestSpinHaarEquivalence (spinChargedSpace)
open D4FluxActualVectorSpinContinuousCharge (vectorCharged vector_charge_iff)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged)
open D4FluxActualSpinVectorSlotCoordinates (readSlots readMono mono_read_formula)
open D4FluxActualTransverseRankFromScalarFischer (Kernel values coexactEquiv)
open D4FluxActualVectorSpinFiniteSource (transverseSource)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def fullSource (b:Bool) (p:ℕ) (q:ℤ):Submodule ℂ (Kernel b p) where
  carrier:={w|∀i:Axis,totalCharged (q-weight i) (readMono b p w.val i).val}
  zero_mem':=by intro i t c s;simp
  add_mem':=by
    intro u v hu hv i
    have E:(readMono b p (u+v).val i).val=
        (readMono b p u.val i).val+(readMono b p v.val i).val:=by
      change (readMono b p (u.val+v.val) i).val=_
      rw [map_add];rfl
    rw [E]
    exact (spinChargedSpace _).add_mem (hu i) (hv i)
  smul_mem':=by
    intro a w hw i
    have E:(readMono b p (a • w).val i).val=a • (readMono b p w.val i).val:=by
      change (readMono b p (a • w.val) i).val=_
      rw [map_smul];rfl
    rw [E]
    exact (spinChargedSpace _).smul_mem a (hw i)

theorem fullSource_mem (b:Bool) (p:ℕ) (q:ℤ) (w:Kernel b p):
    w∈fullSource b p q↔vectorCharged q (values b p w.val):=by
  rw [vector_charge_iff]
  constructor
  · intro H i
    rw [←mono_read_formula]
    exact H i
  · intro H i
    change totalCharged (q-weight i) (values b p (readMono b p w.val) i)
    rw [mono_read_formula]
    exact H i

theorem fullSource_reflected (b:Bool) (p:ℕ) (q:ℤ) {w:Kernel b p} (H:w∈fullSource b p q):
    kernelReflect b p w∈fullSource b p (-q):=by
  apply (fullSource_mem b p (-q) _).mpr
  rw [kernel_reflect_values]
  exact actual_vector_charge_reverse ((fullSource_mem b p q w).mp H)

def fullSourceReflection (b:Bool) (p:ℕ) (q:ℤ):fullSource b p q≃ₗ[ℂ]fullSource b p (-q) where
  toFun w:=⟨kernelReflect b p w.val,fullSource_reflected b p q w.2⟩
  invFun w:=⟨kernelReflect b p w.val,(fullSource_mem b p q _).mpr (by
    rw [kernel_reflect_values]
    have E:=actual_vector_charge_reverse ((fullSource_mem b p (-q) w.val).mp w.2)
    simpa only [neg_neg] using E)⟩
  left_inv w:=Subtype.ext (kernel_reflect_twice b p w.val)
  right_inv w:=Subtype.ext (kernel_reflect_twice b p w.val)
  map_add' u v:=Subtype.ext (map_add (kernelReflect b p) u.val v.val)
  map_smul' a u:=Subtype.ext (map_smul (kernelReflect b p) a u.val)


end D4FluxActualTransverseFullChargeReflection
#print axioms AdS4CFT3.D4FluxActualTransverseFullChargeReflection.fullSourceReflection
