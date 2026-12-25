import AdS4CFT3.D4FluxTTPolynomialConstraintCore
import AdS4CFT3.D4FluxWeakTTClosedSpectralSpan
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Actual weak TT Hilbert space is exhausted by finite ordinary layers

The ambient-component Hilbert space is the genuine angular L² space
with eight vector components, each in a fixed output Weyl chirality.
The weak TT space is the annihilator of the normal, gamma and
gradient polynomial tests, not an abstract assumed TT spectrum.
The finite algebraic test-core result descends through evaluation to
the Hilbert projections. The resulting density theorem identifies
the actual closed weak transverse space with the closure of its
ordinary finite spectral layers. The identification of those
layers with the explicit transverse kernels is a separate step. -/
noncomputable section
namespace AdS4CFT3.D4FluxWeakTTActualHilbertReduction
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxOrdinarySphereHilbertCore (Hilb Index B project eigenvalue eigen_injective total)
open D4FluxOrdinarySmoothSpectralResolution (family_weak)
open D4FluxPolynomialAngularDiracQuotient (R E project_mode)
open D4FluxTTPolynomialConstraintCore
open D4FluxWeakSpectralExhaustion (orthogonal_of_wrong dense_annihilator)
open scoped InnerProductSpace
abbrev H:=PiLp 2 (fun _:Axis=>Hilb)
def hEquiv:H≃ₗ[ℂ] (Axis→Hilb):=(PiLp.continuousLinearEquiv 2 ℂ _).toLinearEquiv
def modeMap (b:Bool) (i:Index):(Axis→B b i)→ₗ[ℂ] H:=
  hEquiv.symm.toLinearMap.comp (LinearMap.pi fun a=>(B b i).subtype.comp (LinearMap.proj a))
def BV (b:Bool) (i:Index):Submodule ℂ H:=LinearMap.range (modeMap b i)
instance (b:Bool) (i:Index):FiniteDimensional ℂ (BV b i):=by unfold BV;infer_instance
theorem mem_BV (b:Bool) (i:Index) (v:H):v∈BV b i↔∀a,hEquiv v a∈B b i:=by
  constructor
  · rintro ⟨f,rfl⟩ a
    change (f a).1∈B b i;exact (f a).2
  · intro h
    refine ⟨fun a=>⟨hEquiv v a,h a⟩,?_⟩
    apply hEquiv.injective
    funext a;rfl
def HV (b:Bool):V→ₗ[ℂ] H:=
  hEquiv.symm.toLinearMap.comp (LinearMap.pi
    fun a=>((project b).toLinearMap.comp R.subtype).comp (LinearMap.proj a))
theorem HV_component (b:Bool) (v:V) (a:Axis):hEquiv (HV b v) a=project b (v a).1:=rfl
theorem HV_mode (b:Bool) (i:Index) (v:V) (hv:v∈EV i):HV b v∈BV b i:=by
  rw [mem_BV]
  intro a
  apply project_mode
  exact (Submodule.mem_pi.mp hv a (Set.mem_univ a))
theorem different_orthogonal (b:Bool) {i j:Index} (h:i≠j) {v w:H}
    (hv:v∈BV b i) (hw:w∈BV b j):inner ℂ v w=0:=by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro a _
  exact orthogonal_of_wrong (B b) eigenvalue (eigenvalue j) (hEquiv w a)
    (family_weak b j _ ((mem_BV _ _ _).mp hw a)) i
    (fun H=>h (eigen_injective H).symm) _ ((mem_BV _ _ _).mp hv a)

theorem dense_vector_annihilator (b:Bool) (v:H)
    (h:∀i w,w∈BV b i→inner ℂ w v=0):v=0:=by
  apply hEquiv.injective
  funext a
  change hEquiv v a=0
  apply dense_annihilator (B b) (total b)
  intro i w hw
  let z:=modeMap b i (LinearMap.single ℂ (fun _ :Axis=>B b i) a ⟨w,hw⟩)
  have hz:z∈BV b i:=⟨_,rfl⟩
  have Q:=h i z hz
  rw [PiLp.inner_apply,Finset.sum_eq_single a] at Q
  · simpa [z,modeMap,hEquiv] using Q
  · intro j _ hj
    have Z:hEquiv z j=0:=by
      change (Pi.single (M:=fun _:Axis=>B b i) a ⟨w,hw⟩ j).1=0
      rw [Pi.single_eq_of_ne hj]
      rfl
    change inner ℂ (hEquiv z j) (hEquiv v j)=0
    rw [Z,inner_zero_left]
  · simp
theorem vector_total (b:Bool):(⨆i,BV b i).topologicalClosure=⊤:=by
  let S:= (⨆i,BV b i).topologicalClosure
  have HS:Sᗮ=⊥:=by
    apply eq_bot_iff.mpr
    intro v hv
    change v=0
    apply dense_vector_annihilator b
    intro i w hw
    exact Submodule.inner_right_of_mem_orthogonal
      ((Submodule.le_topologicalClosure _) ((le_iSup (BV b) i) hw)) hv
  have hc:IsClosed (S:Set H):=Submodule.isClosed_topologicalClosure _
  letI:CompleteSpace S:=hc.completeSpace_coe
  change S=⊤
  calc
    S=Sᗮᗮ:=S.orthogonal_orthogonal.symm
    _=(⊥:Submodule ℂ H)ᗮ:=congrArg Submodule.orthogonal HS
    _=⊤:=Submodule.bot_orthogonal_eq_top
def tests (b:Bool):Submodule ℂ H:=C.map (HV b)
def transverse (b:Bool):Submodule ℂ H:=(tests b)ᗮ
theorem normal_test_mem (b:Bool) (f:D4FluxRaritaActualPolynomialOps.F):
    HV b (normalTest f)∈tests b:=⟨_,normal_mem f,rfl⟩
theorem gamma_test_mem (b:Bool) (f:D4FluxRaritaActualPolynomialOps.F):
    HV b (gammaTest f)∈tests b:=⟨_,gamma_mem f,rfl⟩
theorem gradient_test_mem (b:Bool) (f:D4FluxRaritaActualPolynomialOps.F):
    HV b (gradientTest f)∈tests b:=⟨_,gradient_mem f,rfl⟩

theorem projection_tests (b:Bool) (i:Index) (c:H) (hc:c∈tests b):
    (BV b i).starProjection c∈tests b:=by
  obtain ⟨v,hv,rfl⟩:=hc
  obtain ⟨f,hf,Hf,HC⟩:=selected_constraint hv i
  have E:(BV b i).starProjection (HV b v)=HV b (f i):=by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (HV_mode b i _ (hf i))
    intro w hw
    have G:HV b v=∑j∈f.support,HV b (f j):=by
      rw [←Hf,Finsupp.sum,map_sum]
    rw [inner_sub_left,G,sum_inner]
    by_cases hi:i∈f.support
    · rw [Finset.sum_eq_single i]
      · rw [sub_self]
      · intro j _ hj
        exact different_orthogonal b hj (HV_mode b j _ (hf j)) hw
      · intro H
        exact False.elim (H hi)
    · have Z:f i=0:=Finsupp.notMem_support_iff.mp hi
      rw [Z,map_zero,inner_zero_left,sub_zero]
      exact Finset.sum_eq_zero fun j hj=>different_orthogonal b
        (fun E=>hi (by rwa [←E])) (HV_mode b j _ (hf j)) hw
  rw [E]
  exact ⟨_,HC,rfl⟩
theorem complete (b:Bool):
    (⨆i:Index,BV b i⊓transverse b).topologicalClosure=transverse b:=
  D4FluxWeakTTClosedSpectralSpan.complete (BV b) (tests b) (vector_total b) (projection_tests b)
end D4FluxWeakTTActualHilbertReduction
#print axioms AdS4CFT3.D4FluxWeakTTActualHilbertReduction.complete
