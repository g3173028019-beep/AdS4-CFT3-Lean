import AdS4CFT3.D4FluxActualFormCartanJointRank
import AdS4CFT3.D4FluxActualCoexactFormLayers
import AdS4CFT3.D4FluxActualFormCircleCharacter

/-! # True full-Cartan coexact form Haar dimensions on every lens quotient

The original Hopf generator is exactly the sum of the
four real generators, giving the full integer sum as
the original continuous Hopf character of a fixed
Cartan sector. Its actual deck equivariance is therefore
a whole-sector divisibility condition. The original
radial construction of coexact physical angular forms
intertwines every plane generator and is faithfully
embedded in genuine sphere Haar space. Its rank equals
the actual joint closed/coclosed Cartan dimension just
derived, including the geometric lens projection.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanLensHaarRank
open D4FluxActualFormCartanGenerator (formCartan formCartan_mem true_Hopf_generator_sum true_form_cartan_map plane_radial)
open D4FluxActualFormCartanDoubleFischer (Joint)
open D4FluxActualFormCartanJointRank (jointCartanRank jointCartanMultiplicity exact_joint_cartan_rank)
open D4FluxActualCoexactFormLayers (Source sourceRep sourceRep_injective)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualFormHopfGenerator (charge charge_mem)
open D4FluxActualFormCircleCharacter (circle phase angle circle_charged deck_phase_iff)
open D4FluxActualAmbientExteriorForms (Form)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem form_cartan_total_Hopf {q:Fin 4→ℤ} {T:Form} (H:T∈formCartan q):
    T∈charge (∑a:Fin 4,q a):=by
  apply (charge_mem _ _).mpr
  rw [true_Hopf_generator_sum]
  simp_rw [(formCartan_mem _ _).mp H]
  rw [←Finset.sum_smul,←Finset.mul_sum,←Int.cast_sum]

def formDeckSpace (k:ℕ) (m:ℤ):Submodule ℂ Form where
  carrier:={T|circle (angle k) T=phase m (angle k) • T}
  zero_mem':=by simp
  add_mem':=by intro T U TH UH;change circle (angle k) (T+U)=_;rw [map_add,TH,UH,smul_add]
  smul_mem':=by intro a T TH;change circle (angle k) (a • T)=_;rw [map_smul,TH,smul_comm]

theorem full_form_cartan_lens_select {q:Fin 4→ℤ} {k:ℕ} (hk:0<k) {m:ℤ} {T:Form}
    (H:T∈formCartan q) (D:(k:ℤ)∣(∑a:Fin 4,q a)-m):T∈formDeckSpace k m:=by
  change circle (angle k) T=phase m (angle k) • T
  rw [circle_charged _ (form_cartan_total_Hopf H),(deck_phase_iff hk _ _).mpr D]

theorem full_form_cartan_lens_zero {q:Fin 4→ℤ} {k:ℕ} (hk:0<k) {m:ℤ} {T:Form}
    (H:T∈formCartan q) (E:T∈formDeckSpace k m) (N:¬(k:ℤ)∣(∑a:Fin 4,q a)-m):T=0:=by
  by_contra Z
  have A:phase (∑a:Fin 4,q a) (angle k) • T=phase m (angle k) • T:=
    (circle_charged _ (form_cartan_total_Hopf H)).symm.trans E
  have W:=smul_left_injective ℂ Z A
  exact N ((deck_phase_iff hk _ _).mp W)

def cartanJointLens (n p k:ℕ) (q:Fin 4→ℤ) (m:ℤ):Submodule ℂ Form:=
  Joint (n:ℂ) ((p+1:ℕ):ℂ) q⊓formDeckSpace k m

theorem true_joint_CartanLens_all_or_zero (n p k:ℕ) (hk:0<k) (q:Fin 4→ℤ) (m:ℤ):
    cartanJointLens n p k q m=if (k:ℤ)∣(∑a:Fin 4,q a)-m then Joint (n:ℂ) ((p+1:ℕ):ℂ) q else ⊥:=by
  by_cases D:(k:ℤ)∣(∑a:Fin 4,q a)-m
  · rw [if_pos D]
    apply le_antisymm inf_le_left
    intro f F
    exact ⟨F,full_form_cartan_lens_select hk F.2 D⟩
  · rw [if_neg D]
    apply le_antisymm _ bot_le
    intro f F
    exact full_form_cartan_lens_zero hk F.1.2 F.2 D

def jointCartanInclusion (n p k:ℕ) (q:Fin 4→ℤ) (m:ℤ):cartanJointLens n p k q m→ₗ[ℂ]Source n p where
  toFun T:=⟨T.val,T.2.1.1⟩
  map_add' T U:=Subtype.ext rfl
  map_smul' a T:=Subtype.ext rfl

def formCartanLensRep (n p k:ℕ) (q:Fin 4→ℤ) (m:ℤ):cartanJointLens n p k q m→ₗ[ℂ]H p:=
  (sourceRep n p).comp (jointCartanInclusion n p k q m)

theorem formCartanLensRep_inj (n p k:ℕ) (q:Fin 4→ℤ) (m:ℤ):
    Function.Injective (formCartanLensRep n p k q m):=by
  intro T U E
  have W:=sourceRep_injective n p E
  exact Subtype.ext (congrArg (fun x:Source n p=>x.val) W)

theorem actual_coexact_form_Cartan_lens_Haar_rank (n p k:ℕ) (hp:p≤7) (hk:0<k) (q:Fin 4→ℤ) (m:ℤ):
    Module.finrank ℂ (LinearMap.range (formCartanLensRep n p k q m))=
      if (k:ℤ)∣(∑a:Fin 4,q a)-m then jointCartanMultiplicity q n (p+1) else 0:=by
  rw [LinearMap.finrank_range_of_inj (formCartanLensRep_inj n p k q m),
    true_joint_CartanLens_all_or_zero n p k hk q m]
  by_cases D:(k:ℤ)∣(∑a:Fin 4,q a)-m
  · rw [if_pos D,if_pos D]
    exact exact_joint_cartan_rank q n (p+1) (by omega)
  · rw [if_neg D,if_neg D,finrank_bot]

end D4FluxActualFormCartanLensHaarRank
#print axioms AdS4CFT3.D4FluxActualFormCartanLensHaarRank.actual_coexact_form_Cartan_lens_Haar_rank
