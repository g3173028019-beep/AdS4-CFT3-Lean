import AdS4CFT3.D4FluxRaritaHopfFischerRank
import AdS4CFT3.D4FluxRaritaHopfOrdinaryMultiplicity
import AdS4CFT3.D4FluxActualFermionCentralCharacter

/-! # Full/zero central selection in the actual null Dirac coefficient kernels

Identify the actual previous spinor totalWeight on null
polynomial coefficients with the actual Fock/exterior
central parity. This is not an abstract SO(8) restriction:
if the degree, chirality and vector-slot shift produce the
allowed residue then the polynomial constraint imposes no
further conditions. Otherwise every coefficient must vanish.
The theorem is valid for every homogeneous monogenic sector,
including each individual null vector slot entering the
actual tangency kernel, with its own physical charge shift.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFermionNullCentralRanks
open D4FluxActualFermionCentralCharacter (chiralityBit character fockWeight spinor_parity)
open D4FluxActualNullCoframeTransform (weight positive)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxRaritaHopfNullClifford (vectorWeight spinWeight)
open D4FluxRaritaHopfPolynomialCharge (monoWeight totalWeight selected)
open D4FluxRaritaHopfChargeKernelRank (NM NM_mem)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaActualChiralParity (grading actual_chiral_iff)
open D4FluxRaritaPolynomialGrades (hom)
open D4FluxRaritaPolynomialChirality (chiral)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false

theorem same_axis_weight (i:Axis):vectorWeight i=weight i:=by
  simp [vectorWeight,weight,positive]
theorem same_mono_weight (e:Axis→₀ℕ):monoWeight e=polynomialWeight e:=by
  unfold monoWeight polynomialWeight
  simp only [same_axis_weight]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ h=>by simp [Finsupp.notMem_support_iff.mp h])
theorem same_character (b:Bool) (s:Ket) (e:Axis→₀ℕ):totalWeight b s e=character b s e:=by
  unfold totalWeight character
  rw [same_mono_weight]
  rfl

theorem supported_coefficient {b c:Bool} {p:ℕ} {f:F} {s:Ket} {e:Axis→₀ℕ}
    (h:hom actual (p:ℂ) f) (C:chiral grading b f) (E:(f c s).coeff e≠0):
    c=b ∧ e.degree=p:=by
  constructor
  · by_contra T
    exact E (by rw [(actual_chiral_iff _ _).mp C c T s];rfl)
  · by_contra T
    exact E (((actual_hom_iff _ _).mp h c s).coeff_eq_zero T)

theorem coefficient_residue {b c:Bool} {p:ℕ} {f:F} {s:Ket} {e:Axis→₀ℕ}
    (h:hom actual (p:ℂ) f) (C:chiral grading b f) (E:(f c s).coeff e≠0):
    (2:ℤ)∣totalWeight c s e-(p:ℤ)-chiralityBit b:=by
  obtain ⟨rfl,P⟩:=supported_coefficient h C E
  rw [same_character,←P]
  exact spinor_parity b s e

def central (t m:ℤ) (q:ℤ):Prop:=(2:ℤ)∣q+t-m
instance (t m:ℤ):DecidablePred (central t m):=fun q=>inferInstanceAs (Decidable ((2:ℤ)∣q+t-m))

theorem shift_iff (b:Bool) (p:ℕ) (q t m:ℤ)
    (h:(2:ℤ)∣q-(p:ℤ)-chiralityBit b):
    central t m q↔(2:ℤ)∣(p:ℤ)+chiralityBit b+t-m:=by
  unfold central
  obtain ⟨a,A⟩:=h
  constructor
  · rintro ⟨v,V⟩
    refine ⟨v-a,?_⟩
    omega
  · rintro ⟨v,V⟩
    refine ⟨v+a,?_⟩
    omega

theorem selected_all {b:Bool} {p:ℕ} {f:F} (h:hom actual (p:ℂ) f)
    (C:chiral grading b f) {t m:ℤ} (H:(2:ℤ)∣(p:ℤ)+chiralityBit b+t-m):
    selected (central t m) f:=by
  intro c s e E
  exact (shift_iff b p _ t m (coefficient_residue h C E)).mpr H

theorem selection_zero {b:Bool} {p:ℕ} {f:F} (h:hom actual (p:ℂ) f)
    (C:chiral grading b f) {t m:ℤ} (H:¬ (2:ℤ)∣(p:ℤ)+chiralityBit b+t-m)
    (S:selected (central t m) f):f=0:=by
  funext c s
  ext e
  change (f c s).coeff e=0
  by_contra E
  exact H ((shift_iff b p _ t m (coefficient_residue h C E)).mp (S c s e E))

theorem central_kernel (b:Bool) (p:ℕ) (t m:ℤ):
    NM (central t m) b (p:ℂ)=
      if (2:ℤ)∣(p:ℤ)+chiralityBit b+t-m then NM (fun _=>True) b (p:ℂ) else ⊥:=by
  by_cases H:(2:ℤ)∣(p:ℤ)+chiralityBit b+t-m
  · rw [if_pos H]
    apply le_antisymm
    · intro f hf
      have E:=(NM_mem _ _ _ _).mp hf
      exact (NM_mem _ _ _ _).mpr ⟨E.1,fun _ _ _ _=>trivial,E.2.2⟩
    · intro f hf
      have E:=(NM_mem _ _ _ _).mp hf
      exact (NM_mem _ _ _ _).mpr ⟨E.1,selected_all E.1.1 E.1.2 H,E.2.2⟩
  · rw [if_neg H]
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    have E:=(NM_mem _ _ _ _).mp hf
    exact selection_zero E.1.1 E.1.2 H E.2.1

theorem central_kernel_rank (b:Bool) (p:ℕ) (t m:ℤ):
    Module.finrank ℂ (NM (central t m) b (p:ℂ))=
      if (2:ℤ)∣(p:ℤ)+chiralityBit b+t-m then Module.finrank ℂ (NM (fun _=>True) b (p:ℂ)) else 0:=by
  rw [central_kernel]
  by_cases H:(2:ℤ)∣(p:ℤ)+chiralityBit b+t-m
  · rw [if_pos H,if_pos H]
  · rw [if_neg H,if_neg H,finrank_bot]

theorem vector_center (i:Axis) (b:Bool) (p:ℕ) (m:ℤ):
    Module.finrank ℂ (NM (central (vectorWeight i) m) b (p:ℂ))=
      if (2:ℤ)∣(p:ℤ)+chiralityBit b+1-m then Module.finrank ℂ (NM (fun _=>True) b (p:ℂ)) else 0:=by
  rw [central_kernel_rank]
  have H:(2:ℤ)∣vectorWeight i-1:=by
    rw [same_axis_weight]
    exact D4FluxActualFermionCentralCharacter.vector_parity i
  obtain ⟨a,A⟩:=H
  have E:((2:ℤ)∣(p:ℤ)+chiralityBit b+vectorWeight i-m)↔(2:ℤ)∣(p:ℤ)+chiralityBit b+1-m:=by
    constructor
    · rintro ⟨v,V⟩
      refine ⟨v-a,?_⟩
      omega
    · rintro ⟨v,V⟩
      refine ⟨v+a,?_⟩
      omega
  simp only [E]

end D4FluxActualFermionNullCentralRanks
#print axioms AdS4CFT3.D4FluxActualFermionNullCentralRanks.central_kernel_rank
