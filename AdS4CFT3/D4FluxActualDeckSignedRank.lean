import AdS4CFT3.D4FluxActualSignedChargeDecomposition
import AdS4CFT3.D4FluxActualHaarCompleteCurlSpectrum

/-! # Exact signed physical lens-space layer rank from actual charge kernels

The ordinary/twisted deck condition on a polynomial form is its
true Hopf eigenphase. Its signed degree-n middle kernel has a
finite window of possible charges, with residue selection mod k.
The charge projectors and finite sum give inverse linear maps
between this actual deck layer and the product of its actual
fixed-charge signed kernels. The radial restriction transfers
this exact rank and charge decomposition to the actual angular
curl layer, not only to a proposed representation character. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualDeckSignedRank
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualClosedMiddleFormSplit (signed signed_mem middle)
open D4FluxActualFormHopfGenerator (charge)
open D4FluxActualFormChargeProjection (project project_same project_other)
open D4FluxActualChargedHarmonicRank (charged charged_finite)
open D4FluxActualSignedChargeDecomposition (signedCharge signed_project chargeWindow residues deckLayer deck_mem deck_project deck_sum)
open D4FluxActualHaarCompleteCurlSpectrum (signedLayer signedRep signed_injective)
open D4FluxActualHaarFormHilbertRestriction (H restrict)
open D4FluxActualFormHomogeneousShellRank (closed_finite)
open D4FluxActualFormCircleCharacter (circle angle phase)
abbrev Residue (n k:ℕ) (m:ℤ):={q:ℤ//q∈residues n k m}

def decomposed (n k:ℕ) (h:Bool) (m:ℤ) (hk:0 < k):
    deckLayer n h k m≃ₗ[ℂ] (∀q:Residue n k m,signedCharge n h q.1) where
  toFun T q:=⟨project q.1 T.1,signed_project n h q.1 T.2.1⟩
  invFun v:=⟨∑q:Residue n k m,(v q).1,(deckLayer n h k m).sum_mem
    (fun q _=>deck_project n h k m q.2 (v q).2 hk)⟩
  left_inv T:=by
    apply Subtype.ext
    change ∑q:Residue n k m,project q.1 T.1=T.1
    have E:=deck_sum hk T.2
    calc
      _=∑q∈residues n k m,project q T.1:=by
        rw [←Finset.attach_eq_univ]
        exact Finset.sum_attach (residues n k m) (fun q=>project q T.1)
      _=T.1:=E
  right_inv v:=by
    funext q
    apply Subtype.ext
    change project q.1 (∑r:Residue n k m,(v r).1)=(v q).1
    rw [map_sum,Finset.sum_eq_single q]
    · exact project_same (v q).2.2
    · intro r _ hn
      exact project_other (v r).2.2 (fun H=>hn (Subtype.ext H))
    · simp
  map_add' T U:=by funext q;apply Subtype.ext;exact map_add _ _ _
  map_smul' r T:=by funext q;apply Subtype.ext;exact map_smul _ _ _
instance signed_finite (n:ℕ) (h:Bool):Module.Finite ℂ (signed n h):=by
  letI:Module.Finite ℂ (middle n):=closed_finite n 4
  have E:signed n h ≤ middle n:=inf_le_left
  exact Submodule.finiteDimensional_of_le E
instance signed_charge_finite (n:ℕ) (h:Bool) (q:ℤ):Module.Finite ℂ (signedCharge n h q):=
  charged_finite _ _
local instance signed_charge_free (n:ℕ) (h:Bool) (q:ℤ):Module.Free ℂ (signedCharge n h q):=
  Module.Free.of_divisionRing ℂ (↥(signedCharge n h q))
theorem actual_deck_rank (n k:ℕ) (h:Bool) (m:ℤ) (hk:0 < k):
    Module.finrank ℂ (deckLayer n h k m)=
      ∑q∈residues n k m,Module.finrank ℂ (signedCharge n h q):=by
  have E:=(decomposed n k h m hk).finrank_eq
  rw [Module.finrank_pi_fintype] at E
  rw [E]
  rw [←Finset.attach_eq_univ]
  exact Finset.sum_attach (residues n k m) (fun q=>Module.finrank ℂ (signedCharge n h q))
def angularRep (n k:ℕ) (h:Bool) (m:ℤ):deckLayer n h k m→ₗ[ℂ] H 3:=
  (restrict 3).comp ((radial actual).comp (deckLayer n h k m).subtype)
def lensAngularLayer (n k:ℕ) (h:Bool) (m:ℤ):Submodule ℂ (H 3):=LinearMap.range (angularRep n k h m)
theorem angular_injective (n k:ℕ) (h:Bool) (m:ℤ):Function.Injective (angularRep n k h m):=by
  intro T U E
  have K:signedRep n h ⟨T.1,T.2.1⟩=signedRep n h ⟨U.1,U.2.1⟩:=E
  exact Subtype.ext (congrArg (fun x:signed n h=>x.1) (signed_injective n h K))
theorem lensAngular_rank (n k:ℕ) (h:Bool) (m:ℤ) (hk:0 < k):
    Module.finrank ℂ (lensAngularLayer n k h m)=
      ∑q∈residues n k m,Module.finrank ℂ (signedCharge n h q):=by
  rw [lensAngularLayer,LinearMap.finrank_range_of_inj (angular_injective n k h m),actual_deck_rank n k h m hk]
theorem ordinary_lens_rank (n k:ℕ) (h:Bool) (hk:0 < k):
    Module.finrank ℂ (lensAngularLayer n k h 0)=
      ∑q∈(chargeWindow n).filter (fun q=>(k:ℤ)∣q),Module.finrank ℂ (signedCharge n h q):=by
  rw [lensAngular_rank n k h 0 hk]
  simp [residues]
theorem deck_into_signed (n k:ℕ) (h:Bool) (m:ℤ):lensAngularLayer n k h m ≤ signedLayer n h:=by
  rintro _ ⟨T,rfl⟩
  exact ⟨⟨T.1,T.2.1⟩,rfl⟩
end D4FluxActualDeckSignedRank
#print axioms AdS4CFT3.D4FluxActualDeckSignedRank.decomposed
#print axioms AdS4CFT3.D4FluxActualDeckSignedRank.ordinary_lens_rank
