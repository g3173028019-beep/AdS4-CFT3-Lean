import AdS4CFT3.D4FluxActualHaarWeakTangentFormSpectrum
import AdS4CFT3.D4FluxActualHaarSignedThreeFormOrthogonality

/-! # Exact complete physical signed curl spectrum of genuine weak L² S⁷ three-forms

There is no degree-zero tangential harmonic three-form. For
degree n+1 each entire genuine polynomial tangent layer is
exactly the direct sum of the two actual radial images of the
closed/coclosed Hodge middle kernels. Both signs are orthogonal
in the true Haar Hilbert space, and different scalar degrees
are orthogonal. The full weak tangential/coclosed physical
Hilbert space is their closed orthogonal span, with no
additional nonpolynomial angular layer. This construction
uses the actual geometric weak tests; an unbounded operator
domain or smooth-to-distribution comparison beyond weak L²
is not silently assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarCompleteCurlSpectrum
open D4FluxAmbientFormOscillator (radial euler degree exterior cartan)
open D4FluxAmbientFormGradeShift (euler_radial degree_radial euler_exterior)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualClosedMiddleFormSplit (signed middle signed_mem)
open D4FluxActualTangentThreeCurlConverse (tangent radial_tangent deRham_radial_middle exactCurlLayer
  all_tangent_modes weight weight_nonzero)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_injective_hom)
open D4FluxActualHaarHarmonicOrthogonality (layer different_degree)
open D4FluxActualHaarWeakTangentFormSpectrum (physicalLayer weak exact_layer complete_weak)
open D4FluxActualHaarSignedThreeFormOrthogonality (opposite_curl)
open D4FluxActualFormLaplacianSurjectivity (negative_euler_zero)
open D4FluxAmbientTangentialHarmonicFormLift (tangent_mem closed_mem)
open scoped InnerProductSpace

def signedRep (n:ℕ) (heavy:Bool):signed n heavy→ₗ[ℂ] H 3:=
  (restrict 3).comp ((radial actual).comp (signed n heavy).subtype)
def signedLayer (n:ℕ) (heavy:Bool):Submodule ℂ (H 3):=LinearMap.range (signedRep n heavy)
theorem signed_apply (n:ℕ) (heavy:Bool) (T:signed n heavy):
    signedRep n heavy T=restrict 3 (radial actual T.1):=rfl
theorem signed_injective (n:ℕ) (heavy:Bool):Function.Injective (signedRep n heavy):=by
  intro T U h
  have hT:=((tangent_mem actual _ _ _).mp (radial_tangent ((signed_mem _ _ _).mp T.2).1)).1.1
  have hU:=((tangent_mem actual _ _ _).mp (radial_tangent ((signed_mem _ _ _).mp U.2).1)).1.1
  have eT:D4FluxAmbientFormOscillator.euler actual (radial actual T.1)=((n+1:ℕ):ℂ) • radial actual T.1:=by
    push_cast
    exact hT.1
  have eU:D4FluxAmbientFormOscillator.euler actual (radial actual U.1)=((n+1:ℕ):ℂ) • radial actual U.1:=by
    push_cast
    exact hU.1
  have E:=restrict_injective_hom (n+1) 3 eT eU hT.2 hU.2 h
  have Q:=congrArg (exterior actual) E
  rw [deRham_radial_middle ((signed_mem _ _ _).mp T.2).1,
    deRham_radial_middle ((signed_mem _ _ _).mp U.2).1] at Q
  apply Subtype.ext
  have K:weight n • (T.1-U.1)=0:=by rw [smul_sub,Q,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp K).resolve_left (weight_nonzero n))
theorem layer_into_physical (n:ℕ) (heavy:Bool):signedLayer n heavy≤physicalLayer 2 (n+1):=by
  rintro _ ⟨T,rfl⟩
  have h:radial actual T.1∈tangent n:=radial_tangent ((signed_mem _ _ _).mp T.2).1
  refine ⟨radial actual T.1,?_,rfl⟩
  simpa [tangent,Nat.cast_add] using h
theorem physical_zero:physicalLayer 2 0=⊥:=by
  apply le_antisymm
  · rintro _ ⟨T,hT,rfl⟩
    have H:=(tangent_mem actual _ _ _).mp hT
    have D:exterior actual T=0:=by
      apply negative_euler_zero (z:=(-1:ℂ)) _ (by norm_num)
      rw [euler_exterior,H.1.1.1,map_smul]
      norm_num
      module
    have E:=cartan actual T
    rw [H.2,D,map_zero,map_zero,zero_add,H.1.1.1,H.1.1.2] at E
    norm_num at E
    have Z:T=0:=(smul_eq_zero.mp E.symm).resolve_left (by norm_num)
    rw [Z,map_zero]
    exact Submodule.zero_mem _
  · exact bot_le
theorem signed_layer_exact (n:ℕ):
    physicalLayer 2 (n+1)=signedLayer n false⊔signedLayer n true:=by
  apply le_antisymm
  · rintro _ ⟨Y,hY,rfl⟩
    have ht:Y∈tangent n:=by simpa [tangent,Nat.cast_add] using hY
    obtain ⟨Yneg,hneg,Ypos,hpos,E⟩:=all_tangent_modes ht
    obtain ⟨T,hT⟩:=(exactCurlLayer n false).surjective ⟨Yneg,hneg⟩
    obtain ⟨U,hU⟩:=(exactCurlLayer n true).surjective ⟨Ypos,hpos⟩
    have N:radial actual T.1=Yneg:=congrArg Subtype.val hT
    have P:radial actual U.1=Ypos:=congrArg Subtype.val hU
    rw [E,map_add,←N,←P]
    exact Submodule.mem_sup.mpr ⟨_,⟨T,rfl⟩,_,⟨U,rfl⟩,rfl⟩
  · exact sup_le (layer_into_physical n false) (layer_into_physical n true)
theorem complete_signed:
    (⨆n:ℕ,⨆heavy:Bool,signedLayer n heavy).topologicalClosure=weak 2:=by
  have E:(⨆n:ℕ,⨆heavy:Bool,signedLayer n heavy)=(⨆n:ℕ,physicalLayer 2 n):=by
    apply le_antisymm
    · apply iSup_le;intro n
      apply iSup_le;intro h
      exact (layer_into_physical n h).trans (le_iSup _ (n+1))
    · apply iSup_le;intro n
      cases n with
      | zero=>rw [physical_zero];exact bot_le
      | succ n=>
        rw [signed_layer_exact]
        exact sup_le ((le_iSup (signedLayer n) false).trans (le_iSup (fun n=>⨆heavy:Bool,signedLayer n heavy) n))
          ((le_iSup (signedLayer n) true).trans (le_iSup (fun n=>⨆heavy:Bool,signedLayer n heavy) n))
  rw [E,complete_weak]

theorem opposite_in_same_layer (n:ℕ) {v w:H 3} (hv:v∈signedLayer n false) (hw:w∈signedLayer n true):
    inner ℂ v w=0:=by
  obtain ⟨T,rfl⟩:=hv
  obtain ⟨U,rfl⟩:=hw
  exact opposite_curl T.2 U.2
theorem different_signed_layers {n m:ℕ} {h k:Bool} (hne:n≠m) {v w:H 3}
    (hv:v∈signedLayer n h) (hw:w∈signedLayer m k):inner ℂ v w=0:=by
  have hv':v∈layer 3 (n+1):=by
    have E:physicalLayer 2 (n+1)≤layer 3 (n+1):=by
      rw [←exact_layer];exact inf_le_left
    exact E (layer_into_physical n h hv)
  have hw':w∈layer 3 (m+1):=by
    have E:physicalLayer 2 (m+1)≤layer 3 (m+1):=by
      rw [←exact_layer];exact inf_le_left
    exact E (layer_into_physical m k hw)
  exact different_degree (by omega) hv' hw'
theorem all_signed_rank (n:ℕ) (heavy:Bool):
    Module.finrank ℂ (signedLayer n heavy)=Module.finrank ℂ (signed n heavy):=
  LinearMap.finrank_range_of_inj (signed_injective n heavy)
end D4FluxActualHaarCompleteCurlSpectrum
#print axioms AdS4CFT3.D4FluxActualHaarCompleteCurlSpectrum.complete_signed
#print axioms AdS4CFT3.D4FluxActualHaarCompleteCurlSpectrum.signed_injective
#print axioms AdS4CFT3.D4FluxActualHaarCompleteCurlSpectrum.all_signed_rank
