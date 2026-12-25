import AdS4CFT3.D4FluxWeakTTModeTangency

/-! # Full weak L² transverse modes lie in the actual physical tower

The finite weak transverse layers have unique homogeneous monogenic
representatives satisfying the exact polynomial tangency identity.
Transport the actual CP52 polynomial kernels to the angular Hilbert
space. Every weak TT finite spectral layer is inside the corresponding
physical kernel image; hence every weak L² TT field lies in the
closed linear span of these actual modes. Zero-degree modes vanish.
No additional distributional spectrum is introduced by completing
the spinor-vector Hilbert space. -/
noncomputable section
namespace AdS4CFT3.D4FluxWeakTTPhysicalTowerSpan
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash tangency)
open D4FluxRaritaActualTowerRank (Kernel valueMap)
open D4FluxRaritaActualTowerPhysicalResidual (coefficients positiveMap)
open D4FluxRaritaSmoothPolynomialLift (tangent component recover_tangency normalField normal_tangent normal_involution)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaChiralKernelRank (CM CM_mem chiralTangent)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxOrdinarySphereHilbertCore (Index)
open D4FluxOrdinarySphereContinuousCore (evF N N_eval)
open D4FluxWeakTTActualHilbertReduction
open D4FluxWeakTTModeTangency
open D4FluxPolynomialAngularDiracQuotient (rep)
open D4FluxOrdinarySmoothSpectralResolution (poly_support normal_support)
open D4FluxOrdinaryPolynomialOrbit (atPoint at_evF)

def negativeRep (p:ℕ) (b:Bool):Kernel p b→ₗ[ℂ] H where
  toFun u:=vectorRep b (coefficients p b u)
  map_add' u v:=by
    change HV b (fun a=>rep (coefficients p b (u+v) a))=
      HV b (fun a=>rep (coefficients p b u a))+HV b (fun a=>rep (coefficients p b v a))
    rw [←map_add]
    congr 1
    funext a
    simp only [Pi.add_apply]
    rw [←rep.map_add]
    rfl
  map_smul' r u:=by
    change HV b (fun a=>rep (coefficients p b (r • u) a))=
      r • HV b (fun a=>rep (coefficients p b u a))
    rw [←map_smul]
    congr 1
    funext a
    simp only [Pi.smul_apply]
    rw [←rep.map_smul]
    rfl
def positiveRep (p:ℕ) (b:Bool):Kernel p (!b)→ₗ[ℂ] H where
  toFun u:=vectorRep b (fun a=>slash actual (coefficients p (!b) u a))
  map_add' u v:=by
    change HV b (fun a=>rep (slash actual (coefficients p (!b) (u+v) a)))=
      HV b (fun a=>rep (slash actual (coefficients p (!b) u a)))+
      HV b (fun a=>rep (slash actual (coefficients p (!b) v a)))
    rw [←map_add]
    congr 1
    funext a
    simp only [Pi.add_apply]
    rw [←rep.map_add,←(slash actual).map_add]
    rfl
  map_smul' r u:=by
    change HV b (fun a=>rep (slash actual (coefficients p (!b) (r • u) a)))=
      r • HV b (fun a=>rep (slash actual (coefficients p (!b) u a)))
    rw [←map_smul]
    congr 1
    funext a
    simp only [Pi.smul_apply]
    rw [←rep.map_smul,←(slash actual).map_smul]
    rfl
def physical (b:Bool) (i:Index):Submodule ℂ H:=
  if i.2 then LinearMap.range (positiveRep i.1 b) else LinearMap.range (negativeRep i.1 b)
theorem negative_apply (p:ℕ) (b:Bool) (u:Kernel p b):
    negativeRep p b u=vectorRep b (coefficients p b u):=rfl
theorem positive_apply (p:ℕ) (b:Bool) (u:Kernel p (!b)):
    positiveRep p b u=vectorRep b (fun a=>slash actual (coefficients p (!b) u a)):=rfl

theorem neg_layer (b:Bool) (p:ℕ) (v:H) (hv:v∈BV b (p,false)⊓transverse b):
    v∈physical b (p,false):=by
  obtain ⟨u,hu⟩:=neg_representatives b p v hv.1
  let W:=fun n:Sphere=>fun a:Axis=>D4FluxRaritaPolynomialFieldJets.evaluate (complexify n.1) (u a).1
  have hs:∀a,D4FluxOrdinarySmoothSpectralResolution.supported b (evF (u a).1):=
    fun a=>poly_support b _ ((CM_mem grading b _ _).mp (u a).2).2
  have ht:=pointwise_normal (fun a=>(u a).1) hs (by rw [hu];exact hv.2)
  have ht':tangent W:=by
    simpa only [W,at_evF,D4FluxActualOrdinarySphereModes.value] using ht
  have K:chiralTangent grading b (p:ℂ) u=0:=Subtype.ext
    (recover_tangency p b u W (fun a n=>rfl) ht')
  let k:Kernel p b:=⟨u,K⟩
  refine ⟨k,?_⟩
  rw [negative_apply]
  exact hu
theorem pos_layer (b:Bool) (p:ℕ) (v:H) (hv:v∈BV b (p,true)⊓transverse b):
    v∈physical b (p,true):=by
  obtain ⟨u,hu⟩:=pos_representatives b p v hv.1
  let W:=fun n:Sphere=>fun a:Axis=>D4FluxRaritaPolynomialFieldJets.evaluate (complexify n.1) (u a).1
  have hs:∀a,D4FluxOrdinarySmoothSpectralResolution.supported b (evF (slash actual (u a).1)):=by
    intro a
    rw [←N_eval]
    exact normal_support b _ ((CM_mem grading (!b) _ _).mp (u a).2).2
  have ht:=pointwise_normal (fun a=>slash actual (u a).1) hs (by rw [hu];exact hv.2)
  have HT:tangent (normalField W):=by
    have HW:(fun n a=>atPoint (evF (slash actual (u a).1)) n)=normalField W:=by
      funext n a
      exact (at_evF _ _).trans (D4FluxActualOrdinarySphereModes.slash_eval _ _)
    rwa [HW] at ht
  have ht':tangent W:=by
    have Q:=normal_tangent HT
    rwa [normal_involution] at Q
  have K:chiralTangent grading (!b) (p:ℂ) u=0:=Subtype.ext
    (recover_tangency p (!b) u W (fun a n=>rfl) ht')
  let k:Kernel p (!b):=⟨u,K⟩
  refine ⟨k,?_⟩
  rw [positive_apply]
  exact hu
theorem layer (b:Bool) (i:Index):BV b i⊓transverse b≤physical b i:=by
  rcases i with ⟨p,s⟩
  cases s
  · exact fun v hv=>neg_layer b p v hv
  · exact fun v hv=>pos_layer b p v hv
theorem full_L2_containment (b:Bool):
    transverse b≤(⨆i:Index,physical b i).topologicalClosure:=by
  rw [←complete b]
  apply Submodule.topologicalClosure_minimal
  · exact iSup_le fun i=>(layer b i).trans ((le_iSup (physical b) i).trans (Submodule.le_topologicalClosure _))
  · exact Submodule.isClosed_topologicalClosure _
theorem bottom_zero (b s:Bool):physical b (0,s)=⊥:=by
  cases s
  · change LinearMap.range (negativeRep 0 b)=⊥
    apply eq_bot_iff.mpr
    rintro _ ⟨u,rfl⟩
    rw [D4FluxRaritaNoConstantTransverse.bottom b u,map_zero]
    exact Submodule.zero_mem _
  · change LinearMap.range (positiveRep 0 b)=⊥
    apply eq_bot_iff.mpr
    rintro _ ⟨u,rfl⟩
    rw [D4FluxRaritaNoConstantTransverse.bottom (!b) u,map_zero]
    exact Submodule.zero_mem _
end D4FluxWeakTTPhysicalTowerSpan
#print axioms AdS4CFT3.D4FluxWeakTTPhysicalTowerSpan.full_L2_containment
#print axioms AdS4CFT3.D4FluxWeakTTPhysicalTowerSpan.bottom_zero
