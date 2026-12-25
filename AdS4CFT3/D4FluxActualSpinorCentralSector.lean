import AdS4CFT3.D4FluxActualCentralSpinorSphere

/-! # Exact genuine finite central character projection in physical field images

Use actual antipodal argument and actual Fock lift on
the continuous spin or vector-spinor field representatives.
For any injective finite source-to-field map whose actual
central action is the single character q, its physical
deck eigensector of character m is exactly the whole
source when 2|(q−m), or the zero submodule otherwise.
This is a genuine field-level statement, not a formal
selection of a predicted multiplicity.

The actual squared-integrable Haar images inherit the
same exact dimension because continuous-to-Haar
restriction is injective. The generic sector mechanism
is valid for either ordinary spinors (one field) or
vector-spinors (ambient index family with the extra
central vector sign).
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinorCentralSector
open D4FluxActualCentralSpinorSphere (centralField antipode)
open D4FluxActualRealScalarSpinGradientNorm (Field)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
variable {I T W:Type*} [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]

def values:(I→Field)→ₗ[ℂ](I→Sphere→Ket→ℂ) where
  toFun w i n s:=w i s n
  map_add' v w:=by funext i n s;rfl
  map_smul' a w:=by funext i n s;rfl
theorem values_inj:Function.Injective (values (I:=I)):=by
  intro u v H
  funext i s
  ext n
  exact congrFun (congrFun (congrFun H i) n) s

def central (b slot:Bool):(I→Field)→ₗ[ℂ](I→Sphere→Ket→ℂ) where
  toFun w i n s:=centralField b slot (w i) n s
  map_add' u v:=by
    funext i n s
    simp [centralField,Pi.add_apply,mul_add]
  map_smul' a v:=by
    funext i n s
    simp [centralField,Pi.smul_apply,smul_eq_mul]
    ring

def sector (b slot:Bool) (m:ℤ) (R:T→ₗ[ℂ](I→Field)):Submodule ℂ T:=
  LinearMap.ker ((central b slot).comp R-(phase m (angle 2)) • values.comp R)

theorem sector_mem (b slot:Bool) (m:ℤ) (R:T→ₗ[ℂ](I→Field)) (t:T):
    t∈sector b slot m R↔central b slot (R t)=phase m (angle 2) • values (R t):=by
  change central b slot (R t)-phase m (angle 2) • values (R t)=0↔_
  exact sub_eq_zero

theorem exact_sector (b slot:Bool) (q m:ℤ) (R:T→ₗ[ℂ](I→Field))
    (hR:Function.Injective R)
    (hc:∀t,central b slot (R t)=phase q (angle 2) • values (R t)):
    sector b slot m R=if (2:ℤ)∣q-m then ⊤ else ⊥:=by
  by_cases H:(2:ℤ)∣q-m
  · rw [if_pos H]
    apply le_antisymm le_top
    intro t _
    apply (sector_mem b slot m R t).mpr
    rw [hc t,(deck_phase_iff (by decide:0<2) q m).mpr H]
  · rw [if_neg H]
    apply (Submodule.eq_bot_iff _).mpr
    intro t ht
    have E:=(sector_mem b slot m R t).mp ht
    rw [hc t] at E
    have A:(phase q (angle 2)-phase m (angle 2)) • values (R t)=0:=by
      rw [sub_smul,E,sub_self]
    have N:phase q (angle 2)-phase m (angle 2)≠0:=by
      intro Z
      exact H ((deck_phase_iff (by decide:0<2) q m).mp (sub_eq_zero.mp Z))
    have Z:values (R t)=0:=(smul_eq_zero.mp A).resolve_left N
    apply hR
    apply values_inj
    rw [Z,map_zero,map_zero]

theorem sector_rank (b slot:Bool) (q m:ℤ) (R:T→ₗ[ℂ](I→Field))
    (hR:Function.Injective R)
    (hc:∀t,central b slot (R t)=phase q (angle 2) • values (R t)):
    Module.finrank ℂ (sector b slot m R)=if (2:ℤ)∣q-m then Module.finrank ℂ T else 0:=by
  rw [exact_sector b slot q m R hR hc]
  by_cases H:(2:ℤ)∣q-m
  · rw [if_pos H,if_pos H,finrank_top]
  · rw [if_neg H,if_neg H,finrank_bot]

def physicalSector (b slot:Bool) (m:ℤ) (R:T→ₗ[ℂ](I→Field)) (K:T→ₗ[ℂ]W):Submodule ℂ W:=
  LinearMap.range (K.comp (sector b slot m R).subtype)
theorem physical_sector_rank (b slot:Bool) (q m:ℤ) (R:T→ₗ[ℂ](I→Field)) (K:T→ₗ[ℂ]W)
    (hR:Function.Injective R) (hK:Function.Injective K)
    (hc:∀t,central b slot (R t)=phase q (angle 2) • values (R t)):
    Module.finrank ℂ (physicalSector b slot m R K)=
      if (2:ℤ)∣q-m then Module.finrank ℂ T else 0:=by
  have H : Function.Injective (K.comp (sector b slot m R).subtype) := by
    intro x y E
    apply Subtype.ext
    exact hK E
  rw [physicalSector,LinearMap.finrank_range_of_inj H,
    sector_rank b slot q m R hR hc]

end D4FluxActualSpinorCentralSector
#print axioms AdS4CFT3.D4FluxActualSpinorCentralSector.physical_sector_rank
