import AdS4CFT3.D4FluxActualVectorSpinFiniteSource
import AdS4CFT3.D4FluxRealSphereAngularMeasure

/-! # Genuine all-degree finite transverse projection in physical Haar Hilbert space

Use the exact finite vector×constant-Fock source of a
fixed Weyl chirality. The coordinatewise real-sphere
polynomial evaluation map is injective by homogeneous
restriction and actual full-support Haar embedding, so
its true transverse Dirac kernel has the same dimension
as the finite coefficient kernel without loss of modes.

Construct the Hilbert orthogonal projection onto this
actual finite-dimensional TT image. Since individual Fock
basis polarizations times arbitrary genuine coexact
vectors span the entire source, their projected true
Haar fields span the complete image of the transverse
kernel in each degree. This is an all-degree angular
counterpart to the explicit rank160 lowest projection,
not a claim of its explicit coefficient matrix at
higher degrees or new proof of the full 11d SUSY algebra.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualAllDegreeRaritaHaarProjection
open D4FluxActualVectorSpinFiniteSource (vectorSource vectorSource_mem transverseSource)
open D4FluxActualAllDegreeVectorSpinCoupling (vectorHarmonic)
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxRaritaHomogeneousSphereRestriction (eval_injective)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxRealSphereAngularMeasure (HilbScalar embed embed_inj)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

abbrev Hilbert:=PiLp 2 (fun _:Axis×Ket=>HilbScalar)
abbrev FiniteSource (n:ℕ):=Ket→vectorSource n

def entry (n:ℕ) (x:Axis×Ket):FiniteSource n→ₗ[ℂ]P where
  toFun v:=(v x.2).1 x.1
  map_add' v w:=rfl
  map_smul' r v:=rfl

def sphereHaar (n:ℕ):FiniteSource n→ₗ[ℂ]Hilbert:=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar)).symm.toLinearMap.comp
    (LinearMap.pi fun x=>embed.toLinearMap.comp (evalPoly.toLinearMap.comp (entry n x)))

theorem sphereHaar_coords (n:ℕ) (v:FiniteSource n) (x:Axis×Ket):
    (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar) (sphereHaar n v)) x=
      embed (evalPoly ((v x.2).1 x.1)):=by
  simp [sphereHaar,entry]

theorem Haar_injective (n:ℕ):Function.Injective (sphereHaar n):=by
  intro v w H
  funext s
  apply Subtype.ext
  funext i
  have Q:embed (evalPoly ((v s).1 i))=embed (evalPoly ((w s).1 i)):=by
    have R:=congrArg (fun z:Hilbert=>(PiLp.continuousLinearEquiv 2 ℂ
      (fun _:Axis×Ket=>HilbScalar) z) (i,s)) H
    simpa only [sphereHaar_coords] using R
  have V:((v s).1 i).IsHomogeneous n:=(homogeneous_iff _ _).mp
    (((vectorSource_mem n _).mp (v s).2).1 i).1
  have W:((w s).1 i).IsHomogeneous n:=(homogeneous_iff _ _).mp
    (((vectorSource_mem n _).mp (w s).2).1 i).1
  have R:=embed_inj Q
  exact eval_injective V W (fun x=>by simpa only [eval_apply] using congrArg (fun f=>f x) R)

def TTmap (c:Bool) (n:ℕ):transverseSource c n→ₗ[ℂ]Hilbert:=
  (sphereHaar n).comp (transverseSource c n).subtype
theorem TTmap_inj (c:Bool) (n:ℕ):Function.Injective (TTmap c n):=
  (Haar_injective n).comp Subtype.val_injective

def TTlayer (c:Bool) (n:ℕ):Submodule ℂ Hilbert:=LinearMap.range (TTmap c n)
instance TTfinite (c:Bool) (n:ℕ):FiniteDimensional ℂ (TTlayer c n):=by
  unfold TTlayer
  infer_instance
instance TTcomplete (c:Bool) (n:ℕ):CompleteSpace (TTlayer c n):=FiniteDimensional.complete ℂ _
theorem TTrank_exact (c:Bool) (n:ℕ):
    Module.finrank ℂ (TTlayer c n)=Module.finrank ℂ (transverseSource c n):=
  LinearMap.finrank_range_of_inj (TTmap_inj c n)

def singlePolar (n:ℕ) (s:Ket) (v:vectorSource n):FiniteSource n:=
  fun t=>if t=s then v else 0
theorem source_expansion (n:ℕ) (v:FiniteSource n):
    ∑s:Ket,singlePolar n s (v s)=v:=by
  funext t
  simp [singlePolar,Finset.sum_apply]

def coupled (c:Bool) (n:ℕ) (s:Ket) (v:vectorSource n):Hilbert:=
  (TTlayer c n).starProjection (sphereHaar n (singlePolar n s v))
def couplings (c:Bool) (n:ℕ):Set Hilbert:=Set.range (fun x:Ket×vectorSource n=>coupled c n x.1 x.2)

theorem coupling_mem (c:Bool) (n:ℕ) (s:Ket) (v:vectorSource n):
    coupled c n s v∈TTlayer c n:=(TTlayer c n).starProjection_apply_mem _

theorem all_degree_Haar_projection_span (c:Bool) (n:ℕ):
    Submodule.span ℂ (couplings c n)=TTlayer c n:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact coupling_mem c n x.1 x.2
  · intro z hz
    obtain ⟨u,rfl⟩:=hz
    have E:(TTlayer c n).starProjection (sphereHaar n u.1)=sphereHaar n u.1:=
      (TTlayer c n).starProjection_eq_self_iff.mpr ⟨u,rfl⟩
    change sphereHaar n u.1∈_
    rw [←E,←source_expansion n u.1,map_sum,map_sum]
    apply Submodule.sum_mem
    intro s _
    apply Submodule.subset_span
    exact ⟨(s,u.1 s),rfl⟩

end D4FluxActualAllDegreeRaritaHaarProjection
#print axioms AdS4CFT3.D4FluxActualAllDegreeRaritaHaarProjection.all_degree_Haar_projection_span
