import AdS4CFT3.D4FluxActualABJMChiralPhysicalRRank
import AdS4CFT3.D4FluxActualABJMChiralSignedFockLabels

/-! # True signed chiral row letters and actual physical angular basis modes

A positive row in the signed N=2 chiral protected alphabet
has a literal four-component exponent label in the genuine
maximal-R scalar angular eigenspace of degree n and physical
Hopf charge q. Its allowed row Gauss law is exactly lens
descent k|q, independently of n. Each true letter solves the
actual weak angular eigen equation and its standard local
light branch has BPS dimension n/2. Neutral mesonic letters
and negative flux letters are genuine, not removed by a
same-Hopf positive-charge cutoff. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedAngularLetters
open MvPolynomial
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet)
open D4FluxActualHolomorphicFiniteRankStability (emptyRow empty_weight row_nonempty_positive)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight)
open D4FluxActualABJMChiralFixedPhysicalChargeSpan (ExDegreeCharge chiralChargeLayer chargeVector)
open D4FluxActualABJMChiralActualRLayer (actualChiralLayer exact_actual_chiral_layer)
open D4FluxActualABJMChiralPhysicalRRank (weight_degree chiral_angular_descent)
open D4FluxActualABJMChiralSignedLensModes (mixedVector mixed_lens_membership actual_signed_weak signed_light_dimension)
open D4FluxActualScalarWeakLensTower (lens actualWeak eigen)
open D4FluxKKTraceFluxScalarMixing (kinetic ms)
variable (k D:ℕ)
abbrev AngularLetter (k D:ℕ):={e:Ex//e.degree≤D∧(k:ℤ)∣signedWeight (e:Fin 4→ℕ)∧0<e.degree}
def decodeRow (e:AngularLetter k D):RowAlphabet 1 D:=⟨e.val,one_dvd _,by rw [weight_degree];exact e.property.1⟩
theorem decode_charge (e:AngularLetter k D):
    signedWeight (decodeRow k D e).val=signedWeight (e.val:Fin 4→ℕ):=rfl
theorem decode_degree (e:AngularLetter k D):
    weight (decodeRow k D e).val=e.val.degree:=weight_degree e.val
theorem decode_nonempty (e:AngularLetter k D):decodeRow k D e≠emptyRow 1 D:=by
  intro H
  have W:=congrArg (fun s:RowAlphabet 1 D=>weight s.val) H
  rw [decode_degree,empty_weight] at W
  exact (Nat.ne_of_gt e.property.2.2) W
def encodeRow (r:RowAlphabet 1 D) (h:r≠emptyRow 1 D ∧ (k:ℤ)∣signedWeight r.val):AngularLetter k D:=
  ⟨Finsupp.equivFunOnFinite.symm r.val,by
    have E:(Finsupp.equivFunOnFinite.symm r.val:Ex).degree=weight r.val:=by rw [Finsupp.degree_eq_sum];rfl
    rw [E]
    exact ⟨r.property.2,h.2,row_nonempty_positive 1 D r h.1⟩⟩
theorem encode_decode (e:AngularLetter k D):
    encodeRow k D (decodeRow k D e) ⟨decode_nonempty k D e,e.property.2.1⟩=e:=
  Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply _)
theorem decode_encode (r:RowAlphabet 1 D) (h:r≠emptyRow 1 D ∧ (k:ℤ)∣signedWeight r.val):
    decodeRow k D (encodeRow k D r h)=r:=
  Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply _)
theorem decode_injective:Function.Injective (decodeRow k D):=by
  intro e f H
  apply Subtype.ext
  apply Finsupp.equivFunOnFinite.injective
  exact congrArg Subtype.val H
def actualChiralLabel (e:AngularLetter k D):ExDegreeCharge e.val.degree (signedWeight (e.val:Fin 4→ℕ)):=
  ⟨⟨e.val,rfl⟩,rfl⟩
theorem actual_letter_R_Hopf (e:AngularLetter k D):
    mixedVector e.val∈actualChiralLayer e.val.degree (signedWeight (e.val:Fin 4→ℕ)):=by
  rw [←exact_actual_chiral_layer]
  exact Submodule.subset_span ⟨actualChiralLabel k D e,rfl⟩
theorem actual_letter_lens {k:ℕ} (hk:0<k) (e:AngularLetter k D):
    mixedVector e.val∈lens e.val.degree k 0:=
  (mixed_lens_membership hk 0 e.val).mpr (by simpa using e.property.2.1)
theorem actual_letter_weak {k:ℕ} (hk:0<k) (e:AngularLetter k D):
    actualWeak k 0 (eigen e.val.degree) (mixedVector e.val):=
  actual_signed_weak hk _ e.property.2.1
theorem actual_letter_light (e:AngularLetter k D):
    (0 < kinetic e.val.degree↔ 2 ≤ e.val.degree)∧
      ((e.val.degree:ℝ)/2)*((e.val.degree:ℝ)/2-3)=ms e.val.degree/4:=
  signed_light_dimension e.val
theorem every_signed_letter_active (hk:2≤k) (e:AngularLetter k D):0 < kinetic e.val.degree:=by
  apply (actual_letter_light k D e).1.mpr
  rw [←decode_degree]
  exact D4FluxActualABJMChiralSignedFockLabels.nonempty_signed_minimum k D hk
    (decode_nonempty k D e) e.property.2.1
end AdS4CFT3.D4FluxActualABJMChiralSignedAngularLetters
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedAngularLetters.actual_letter_R_Hopf
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedAngularLetters.actual_letter_lens
