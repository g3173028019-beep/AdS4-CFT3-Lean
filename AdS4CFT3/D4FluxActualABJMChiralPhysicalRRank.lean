import AdS4CFT3.D4FluxActualABJMChiralActualRLayer
import AdS4CFT3.D4FluxActualABJMChiralRowBidegreeCount

/-! # Exact physical maximal-R signed KK sector rank and lens projection

The literal chiral scalar harmonic basis of degree a+b
and physical Hopf charge a−b is in bijection with the
actual two A and two B row occupations. Hence the genuine
intrinsic Haar eigenspace (maximal chiral R and fixed
physical Hopf) has dimension (a+1)(b+1); it is generally
smaller than the unselected scalar harmonic charge layer.
The real lens projection retains this entire actual
selected eigenspace iff k divides the signed Hopf congruence,
and otherwise intersects it only in zero. Thus neutral
mesons persist for all k independent of total degree. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralPhysicalRRank
open MvPolynomial
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualScalarNullBidegreeCount (ExDegree4)
open D4FluxActualMultiflavorResidualRing (Row weight)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight)
open D4FluxActualABJMChiralRowBidegreeCount (SignedRowShell exact_signed_shell_card)
open D4FluxActualABJMChiralFixedPhysicalChargeSpan (ExDegreeCharge true_chiral_rank chiralChargeLayer)
open D4FluxActualABJMChiralActualRLayer (actualChiralLayer exact_actual_chiral_layer actual_mem)
open D4FluxActualScalarWeakLensTower (lens weakLensEigen eigen layer_weak)
open D4FluxActualHaarHarmonicOrthogonality (layer)
open D4FluxActualHaarDeckProjection (equivariant_mem)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxActualHaarFormCircleAction (turn)
theorem weight_degree (e:Ex):weight (e:Row)=e.degree:=by rw [weight,Finsupp.degree_eq_sum]
def charge_row_equiv (n:ℕ) (q:ℤ):ExDegreeCharge n q≃SignedRowShell n q where
  toFun e:=⟨e.val.val,by rw [weight_degree,e.val.property];exact ⟨rfl,e.property⟩⟩
  invFun r:=⟨⟨Finsupp.equivFunOnFinite.symm r.val,by rw [Finsupp.degree_eq_sum];exact r.property.1⟩,r.property.2⟩
  left_inv e:=by apply Subtype.ext;apply Subtype.ext;exact Finsupp.equivFunOnFinite.symm_apply_apply e.val.val
  right_inv r:=Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply r.val)
theorem actual_R_charge_rank (a b:ℕ):
    Module.finrank ℂ (actualChiralLayer (a+b) ((a:ℤ)-b))=(a+1)*(b+1):=by
  rw [←exact_actual_chiral_layer,true_chiral_rank,←Nat.card_eq_fintype_card,
    Nat.card_congr (charge_row_equiv _ _),exact_signed_shell_card]
theorem chiral_angular_descent {k:ℕ} (hk:0<k) (n:ℕ) (q m:ℤ) (h:(k:ℤ)∣q-m):
    actualChiralLayer n q≤lens n k m:=by
  intro v hv
  obtain ⟨L,R,C⟩:=(actual_mem n q v).mp hv
  refine ⟨L,?_⟩
  change v∈D4FluxActualHaarDeckProjection.equivariant 0 k m
  rw [equivariant_mem,C,(deck_phase_iff hk q m).mpr h]
theorem no_chiral_wrong_deck {k:ℕ} (hk:0<k) (n:ℕ) (q m:ℤ) (h:¬(k:ℤ)∣q-m):
    actualChiralLayer n q⊓lens n k m=⊥:=by
  apply le_antisymm _ bot_le
  intro v hv
  by_contra H
  have N:v≠0:=by simpa only [Submodule.mem_bot] using H
  have C:=((actual_mem n q v).mp hv.1).2.2 (angle k)
  have E:turn 0 (angle k) v=phase m (angle k) • v:=(equivariant_mem 0 k m v).mp hv.2.2
  rw [C] at E
  exact h ((deck_phase_iff hk q m).mp (smul_left_injective ℂ N E))
theorem exact_chiral_deck_projection {k:ℕ} (hk:0<k) (n:ℕ) (q m:ℤ):
    actualChiralLayer n q⊓lens n k m=if (k:ℤ)∣q-m then actualChiralLayer n q else ⊥:=by
  classical
  by_cases H:(k:ℤ)∣q-m
  · rw [if_pos H,inf_eq_left.mpr (chiral_angular_descent hk n q m H)]
  · rw [if_neg H,no_chiral_wrong_deck hk n q m H]
theorem actual_chiral_lens_rank {k:ℕ} (hk:0<k) (a b:ℕ) (m:ℤ):
    Module.finrank ℂ ((actualChiralLayer (a+b) ((a:ℤ)-b)⊓lens (a+b) k m:Submodule ℂ (H 0)))=
      if (k:ℤ)∣(a:ℤ)-b-m then (a+1)*(b+1) else 0:=by
  by_cases H:(k:ℤ)∣(a:ℤ)-b-m
  · rw [inf_eq_left.mpr (chiral_angular_descent hk (a+b) ((a:ℤ)-b) m H),if_pos H,actual_R_charge_rank]
  · rw [no_chiral_wrong_deck hk (a+b) ((a:ℤ)-b) m H,if_neg H,finrank_bot]
theorem genuine_chiral_weak_mode {k:ℕ} (hk:0<k) (n:ℕ) (q m:ℤ) (h:(k:ℤ)∣q-m)
    {v:H 0} (hv:v∈actualChiralLayer n q):weakLensEigen k m (eigen n) v:=
  layer_weak _ _ _ (chiral_angular_descent hk n q m h hv)
end AdS4CFT3.D4FluxActualABJMChiralPhysicalRRank
#print axioms AdS4CFT3.D4FluxActualABJMChiralPhysicalRRank.actual_chiral_lens_rank
