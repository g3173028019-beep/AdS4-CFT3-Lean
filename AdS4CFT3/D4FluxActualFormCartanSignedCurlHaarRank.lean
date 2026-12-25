import AdS4CFT3.D4FluxActualFormCartanSignedJointRank
import AdS4CFT3.D4FluxActualFormCartanLensHaarRank
import AdS4CFT3.D4FluxActualHaarCompleteCurlSpectrum
import AdS4CFT3.D4FluxActualSphericalThreeFormCurl

/-! # Genuine signed internal three-form curl spectrum resolved by all Cartan weights

Each original actual closed/coclosed middle four-form with
specified geometric four-plane character and actual Hodge
sign produces the genuine tangential three-form curl
eigenfield by the checked real radial contraction. Its
true physical Haar restriction is faithful. The original
lens character selects the full Cartan sector exactly by
the integer total charge congruence. The rank of each
actual signed physical curl layer thus follows from the
independently derived exact signed Cartan joint recurrence,
and its true signed curl eigenvalue is ±(n+4).
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanSignedCurlHaarRank
open D4FluxActualFormCartanSignedDoubleFischer (SJoint)
open D4FluxActualFormCartanSignedJointRank (signedJointCartanRank signedJointCartanMultiplicity exact_signed_joint_cartan_rank)
open D4FluxActualFormCartanLensHaarRank (formDeckSpace full_form_cartan_lens_select full_form_cartan_lens_zero)
open D4FluxActualSignedChargedFischer (eigen_mem)
open D4FluxActualClosedMiddleFormSplit (signed signed_mem eps)
open D4FluxActualHaarCompleteCurlSpectrum (signedRep signed_injective)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualSphericalThreeFormCurl (angularCurl field coneThree helicity frequency actual_curl dimensionlessMass shifted_frequency)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxActualAmbientExteriorForms (Form)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def signedCartanCurlLens (n k:ℕ) (h:Bool) (q:Fin 4→ℤ) (m:ℤ):Submodule ℂ Form:=
  SJoint (n:ℂ) h q⊓formDeckSpace k m

theorem actual_signed_cartan_lens_full_or_zero (n k:ℕ) (hk:0<k) (h:Bool) (q:Fin 4→ℤ) (m:ℤ):
    signedCartanCurlLens n k h q m=if (k:ℤ)∣(∑a:Fin 4,q a)-m then SJoint (n:ℂ) h q else ⊥:=by
  by_cases D:(k:ℤ)∣(∑a:Fin 4,q a)-m
  · rw [if_pos D]
    apply le_antisymm inf_le_left
    intro T E
    exact ⟨E,full_form_cartan_lens_select hk E.1.2 D⟩
  · rw [if_neg D]
    apply le_antisymm _ bot_le
    intro T E
    exact full_form_cartan_lens_zero hk E.1.1.2 E.2 D

def signedCartanCurlInclusion (n k:ℕ) (h:Bool) (q:Fin 4→ℤ) (m:ℤ):
    signedCartanCurlLens n k h q m→ₗ[ℂ]signed n h where
  toFun T:=⟨T.val,(signed_mem _ _ _).mpr ⟨T.2.1.1.1,((eigen_mem _ _ _).mp T.2.1).2⟩⟩
  map_add' T U:=Subtype.ext rfl
  map_smul' a T:=Subtype.ext rfl

def signedCartanCurlRep (n k:ℕ) (h:Bool) (q:Fin 4→ℤ) (m:ℤ):
    signedCartanCurlLens n k h q m→ₗ[ℂ]H 3:=(signedRep n h).comp (signedCartanCurlInclusion n k h q m)

theorem signedCartanCurlRep_inj (n k:ℕ) (h:Bool) (q:Fin 4→ℤ) (m:ℤ):
    Function.Injective (signedCartanCurlRep n k h q m):=by
  intro T U E
  have W:=signed_injective n h E
  exact Subtype.ext (congrArg (fun x:signed n h=>x.val) W)

theorem actual_signed_cartan_curl_Haar_rank (n k:ℕ) (hk:0<k) (h:Bool) (q:Fin 4→ℤ) (m:ℤ):
    Module.finrank ℂ (LinearMap.range (signedCartanCurlRep n k h q m))=
      if (k:ℤ)∣(∑a:Fin 4,q a)-m then signedJointCartanMultiplicity q n h else 0:=by
  rw [LinearMap.finrank_range_of_inj (signedCartanCurlRep_inj n k h q m),
    actual_signed_cartan_lens_full_or_zero n k hk h q m]
  by_cases D:(k:ℤ)∣(∑a:Fin 4,q a)-m
  · rw [if_pos D,if_pos D]
    exact exact_signed_joint_cartan_rank n h q
  · rw [if_neg D,if_neg D,finrank_bot]

theorem actual_cartan_curl_eigen (n k:ℕ) (h:Bool) (q:Fin 4→ℤ) (m:ℤ)
    (T:signedCartanCurlLens n k h q m) (x:Sphere):
    angularCurl (coneThree T.val) x=frequency n h • field (coneThree T.val) x:=by
  have E:=(eigen_mem _ _ _).mp T.2.1
  exact actual_curl E.1.1 h (by simpa [eps,helicity] using E.2) x

end D4FluxActualFormCartanSignedCurlHaarRank
#print axioms AdS4CFT3.D4FluxActualFormCartanSignedCurlHaarRank.actual_signed_cartan_curl_Haar_rank
#print axioms AdS4CFT3.D4FluxActualFormCartanSignedCurlHaarRank.actual_cartan_curl_eigen
