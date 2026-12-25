import AdS4CFT3.D4FluxOrdinarySphereCoreDensity
import AdS4CFT3.D4FluxRealSphereAngularMeasure
import AdS4CFT3.D4FluxWeakSpectralExhaustion

/-! # A dense actual ordinary Weyl eigencore in the true S⁷ L² space

Restrict to either chosen output chirality. The negative ordinary
family comes from that semispinor polynomial sector; the positive
family is normal-Clifford evaluation of the opposite sector.
The uniform dense ordinary core descends to a dense union of those
finite-dimensional eigenspaces in the actual angular-measure L².
A fixed output chirality is kept throughout, so the two ambient
semispinor representations are not spuriously counted twice.
The weak Green-symmetry step can then use spectral exhaustion
to recover an arbitrary smooth eigenfunction in a finite family. -/
noncomputable section
namespace AdS4CFT3.D4FluxOrdinarySphereHilbertCore
open D4FluxOrdinarySphereContinuousCore
open D4FluxOrdinarySphereCoreDensity
open D4FluxRealSphereAngularMeasure
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaActualMonogenicRank (keep keep_hom keep_chiral D_keep)
open D4FluxRaritaChiralKernelRank (CM CM_mem)
open D4FluxRaritaPolynomialGrades (mono)
open D4FluxRaritaPolynomialFieldJets (G evaluate)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxEightCliffordChiralRealization (Ket)
open MeasureTheory
abbrev WeylFun:=Ket→C(Sphere,ℂ)
abbrev Hilb:=PiLp 2 (fun _:Ket=>HilbScalar)
abbrev Index:=ℕ×Bool

def hilbert:WeylFun→L[ℂ] Hilb:=(PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
  (ContinuousLinearMap.pi fun i=>embed.comp (ContinuousLinearMap.proj i))
theorem hilbert_dense:DenseRange hilbert:=by
  let E:=PiLp.continuousLinearEquiv 2 ℂ (fun _:Ket=>HilbScalar)
  have H:DenseRange (Pi.map (fun _:Ket=>embed)):=DenseRange.piMap (fun _=>embed_dense)
  exact E.symm.surjective.denseRange.comp H E.symm.continuous
theorem hilbert_inj:Function.Injective hilbert:=by
  intro f g H
  have E:=congrArg (PiLp.continuousLinearEquiv 2 ℂ (fun _:Ket=>HilbScalar)) H
  funext i
  apply embed_inj
  exact congrFun E i

def restrict (b:Bool):Fun→L[ℂ] WeylFun:=ContinuousLinearMap.proj b
def project (b:Bool):Fun→L[ℂ] Hilb:=hilbert.comp (restrict b)
theorem project_dense (b:Bool):DenseRange (project b):=by
  apply hilbert_dense.comp _ hilbert.continuous
  exact (show Function.Surjective (restrict b) from fun f=>⟨fun _=>f,rfl⟩).denseRange

def negRep (b:Bool) (p:ℕ):CM grading b (p:ℂ)→ₗ[ℂ] Hilb:=
  (project b).toLinearMap.comp (evF.comp (CM grading b (p:ℂ)).subtype)
def posRep (b:Bool) (p:ℕ):CM grading (!b) (p:ℂ)→ₗ[ℂ] Hilb:=
  (project b).toLinearMap.comp (N.comp (evF.comp (CM grading (!b) (p:ℂ)).subtype))
def B (b:Bool) (i:Index):Submodule ℂ Hilb:=
  if i.2 then LinearMap.range (posRep b i.1) else LinearMap.range (negRep b i.1)
instance (b:Bool) (i:Index):FiniteDimensional ℂ (B b i):=by
  rcases i with ⟨p,s⟩
  cases s
  · change FiniteDimensional ℂ (LinearMap.range (negRep b p))
    infer_instance
  · change FiniteDimensional ℂ (LinearMap.range (posRep b p))
    infer_instance

theorem keep_mono (b:Bool) (p:ℕ) (f:F) (h:mono actual (p:ℂ) f):
    mono actual (p:ℂ) (keep b f):=by
  exact ⟨keep_hom b p f h.1,by rw [D_keep,h.2];funext c s;simp [keep]⟩
theorem keep_CM (b:Bool) (p:ℕ) (f:F) (h:mono actual (p:ℂ) f):
    keep b f∈CM grading b (p:ℂ):=
  (CM_mem grading b _ _).mpr ⟨keep_mono b p f h,keep_chiral b f⟩

theorem select_keep (b:Bool) (f:F):evF (keep b f) b=evF f b:=by
  funext s
  change D4FluxRealSpherePolynomialDensity.evalPoly (keep b f b s)=_
  simp [keep,evF]
theorem N_select_keep (b:Bool) (f:F):N (evF (keep (!b) f)) b=N (evF f) b:=by
  funext s
  ext n
  have E:=N_at (evF (keep (!b) f)) n
  have F':=N_at (evF f) n
  rw [show N (evF (keep (!b) f)) b s n=
    D4FluxAmbientSphereCliffordSplit.normal G (complexify n.1)
      (fun c k=>evF (keep (!b) f) c k n) b s from congrFun (congrFun E b) s,
    show N (evF f) b s n=
      D4FluxAmbientSphereCliffordSplit.normal G (complexify n.1)
        (fun c k=>evF f c k n) b s from congrFun (congrFun F' b) s]
  simp only [D4FluxAmbientSphereCliffordSplit.normal_apply,Finset.sum_apply,Pi.smul_apply,
    D4FluxRaritaPolynomialFieldJets.G,D4FluxEightCliffordChiralRealization.G]
  simp [select_keep]
theorem neg_project_mem (b:Bool) (p:ℕ) (f:F) (h:mono actual (p:ℂ) f):
    project b (evF f)∈B b (p,false):=by
  change project b (evF f)∈LinearMap.range (negRep b p)
  refine ⟨⟨keep b f,keep_CM b p f h⟩,?_⟩
  change hilbert (evF (keep b f) b)=hilbert (evF f b)
  rw [select_keep]
theorem pos_project_mem (b:Bool) (p:ℕ) (f:F) (h:mono actual (p:ℂ) f):
    project b (N (evF f))∈B b (p,true):=by
  change project b (N (evF f))∈LinearMap.range (posRep b p)
  refine ⟨⟨keep (!b) f,keep_CM (!b) p f h⟩,?_⟩
  change hilbert (N (evF (keep (!b) f)) b)=hilbert (N (evF f) b)
  rw [N_select_keep]
theorem projected_core (b:Bool):core≤(⨆i:Index,B b i).comap (project b).toLinearMap:=by
  apply Submodule.span_le.mpr
  rintro w ⟨p,f,h,rfl|rfl⟩
  · exact (le_iSup (B b) (p,false)) (neg_project_mem b p f h)
  · exact (le_iSup (B b) (p,true)) (pos_project_mem b p f h)
theorem total (b:Bool):(⨆i:Index,B b i).topologicalClosure=⊤:=by
  apply le_antisymm le_top
  let S:Submodule ℂ Hilb:=(⨆i:Index,B b i).topologicalClosure
  have hs:IsClosed (S:Set Hilb):=Submodule.isClosed_topologicalClosure _
  have H:Set.range (project b)⊆S:=by
    rintro _ ⟨f,rfl⟩
    have A:=mem_closure_image (project b).continuous.continuousAt (uniform_dense f)
    apply (closure_minimal ?_ hs) A
    rintro _ ⟨v,hv,rfl⟩
    exact Submodule.le_topologicalClosure _ (projected_core b hv)
  intro x _
  have E: x∈closure (Set.range (project b)):=project_dense b x
  exact closure_minimal H hs E

def eigenvalue (i:Index):ℝ:=
  if i.2 then (i.1:ℝ)+7/2 else -((i.1:ℝ)+7/2)
theorem eigen_injective:Function.Injective eigenvalue:=by
  rintro ⟨p,b⟩ ⟨q,c⟩ H
  cases b <;>cases c <;>simp [eigenvalue] at H ⊢ <;>try linarith
  all_goals exact_mod_cast H
end D4FluxOrdinarySphereHilbertCore
#print axioms AdS4CFT3.D4FluxOrdinarySphereHilbertCore.total
