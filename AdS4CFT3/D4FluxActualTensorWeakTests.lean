import AdS4CFT3.D4FluxActualScalarHarmonicTop
import AdS4CFT3.D4FluxWeakTTClosedSpectralSpan

/-! # Physical normal, derivative, symmetry and trace tests on the tensor Hilbert space

The finite Cartesian tensor test fields are explicitly
constructed from scalar homogeneous harmonic representatives.
Normal tests and raw Cartesian derivative tests are related by
a two-degree harmonic split; symmetry and trace tests already
belong to one degree. Thus every weak test span is preserved
by the bounded orthogonal projection to any ordinary
harmonic layer. No tensor KK eigenvalue or representation
theory decomposition is used in this projection argument. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorWeakTests
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorHaarHarmonicLayers
open D4FluxActualScalarHarmonicTop
open MvPolynomial
open scoped InnerProductSpace

def normalTest (j:Axis) (f:P):Field:=fun ij=>if ij.2=j then X ij.1*f else 0
def derivativeTest (j:Axis) (f:P):Field:=fun ij=>if ij.2=j then pderiv ij.1 f else 0
def traceTest (f:P):Field:=fun ij=>if ij.1=ij.2 then f else 0
def antiTest (i j:Axis) (f:P):Field:=Pi.single (i,j) f-Pi.single (j,i) f
def topTest (n:ℕ) (j:Axis) (f:P):Field:=fun ij=>if ij.2=j then top n ij.1 f else 0

inductive ValidTest : HT→Prop
  | normal {n:ℕ} {f:P} (h:scalarHarmonic n f) (j:Axis):ValidTest (tensorRep (normalTest j f))
  | derivative {n:ℕ} {f:P} (h:scalarHarmonic n f) (j:Axis):ValidTest (tensorRep (derivativeTest j f))
  | trace {n:ℕ} {f:P} (h:scalarHarmonic n f):ValidTest (tensorRep (traceTest f))
  | anti {n:ℕ} {f:P} (h:scalarHarmonic n f) (i j:Axis):ValidTest (tensorRep (antiTest i j f))
def tests:Submodule ℂ HT:=Submodule.span ℂ {v|ValidTest v}
def weakTT:Submodule ℂ HT:=testsᗮ

theorem zero_harmonic (n:ℕ):scalarHarmonic n 0:=by simp [scalarHarmonic,D4FluxRaritaActualEulerHomogeneity.scalarEuler]
theorem sub_harmonic {n:ℕ} {f g:P} (hf:scalarHarmonic n f) (hg:scalarHarmonic n g):
    scalarHarmonic n (f-g):=by
  unfold scalarHarmonic at *
  constructor
  · simp only [D4FluxRaritaActualEulerHomogeneity.scalarEuler,map_sub,mul_sub,Finset.sum_sub_distrib] at *
    rw [hf.1,hg.1,smul_sub]
  · rw [map_sub,hf.2,hg.2,sub_self]
theorem derivative_layer {n:ℕ} {f:P} (h:scalarHarmonic n f) (j:Axis):
    tensorRep (derivativeTest j f)∈tensorLayer (n-1):=by
  apply (tensorLayer_rep _ _).mpr
  refine ⟨_,?_,rfl⟩
  intro ij
  by_cases H:ij.2=j
  · simpa [derivativeTest,H] using scalar_derivative_or_zero h ij.1
  · simpa [derivativeTest,H] using zero_harmonic (n-1)
theorem top_layer {n:ℕ} {f:P} (h:scalarHarmonic n f) (j:Axis):
    tensorRep (topTest n j f)∈tensorLayer (n+1):=by
  apply (tensorLayer_rep _ _).mpr
  refine ⟨_,?_,rfl⟩
  intro ij
  by_cases H:ij.2=j
  · simpa [topTest,H] using top_harmonic h ij.1
  · simpa [topTest,H] using zero_harmonic (n+1)
theorem trace_layer {n:ℕ} {f:P} (h:scalarHarmonic n f):
    tensorRep (traceTest f)∈tensorLayer n:=by
  apply (tensorLayer_rep _ _).mpr
  refine ⟨_,?_,rfl⟩
  intro ij
  by_cases H:ij.1=ij.2 <;> simp [traceTest,H,h,zero_harmonic]
theorem anti_layer {n:ℕ} {f:P} (h:scalarHarmonic n f) (i j:Axis):
    tensorRep (antiTest i j f)∈tensorLayer n:=by
  apply (tensorLayer_rep _ _).mpr
  refine ⟨_,?_,rfl⟩
  intro ij
  simp only [antiTest,Pi.sub_apply]
  apply sub_harmonic
  · simp only [Pi.single_apply]
    split_ifs <;>simp [h,zero_harmonic]
  · simp only [antiTest,Pi.sub_apply,Pi.single_apply]
    split_ifs <;>simp [h,zero_harmonic]
theorem normal_split (n:ℕ) (j:Axis) (f:P):
    tensorRep (normalTest j f)=tensorRep (topTest n j f)+coeffTop n • tensorRep (derivativeTest j f):=by
  apply coords.injective
  funext ij
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,tensor_coordinate,normalTest,topTest,derivativeTest]
  by_cases H:ij.2=j
  · simpa only [H,if_true] using coordinate_actual_split n ij.1 f
  · simp [H]
theorem top_test {n:ℕ} {f:P} (h:scalarHarmonic n f) (j:Axis):
    tensorRep (topTest n j f)∈tests:=by
  have E:=normal_split n j f
  have F:tensorRep (topTest n j f)=tensorRep (normalTest j f)-coeffTop n • tensorRep (derivativeTest j f):=by
    rw [E,add_sub_cancel_right]
  rw [F]
  exact tests.sub_mem (Submodule.subset_span (ValidTest.normal h j))
    (tests.smul_mem _ (Submodule.subset_span (ValidTest.derivative h j)))
local instance tensorComplete (n:ℕ):CompleteSpace (tensorLayer n):=FiniteDimensional.complete ℂ _
local instance tensorProjection (n:ℕ):(tensorLayer n).HasOrthogonalProjection:=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _
theorem single_layer_projection (m n:ℕ) {v:HT} (hv:v∈tensorLayer n) (ht:v∈tests):
    (tensorLayer m).starProjection v∈tests:=by
  by_cases H:m=n
  · subst m
    rwa [(tensorLayer n).starProjection_eq_self_iff.mpr hv]
  · have E:(tensorLayer m).starProjection v=0:=by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
      intro w hw
      rw [sub_zero]
      exact tensor_layers_orthogonal (Ne.symm H) hv hw
    rw [E];exact tests.zero_mem
theorem valid_projection (m:ℕ) {v:HT} (hv:ValidTest v): (tensorLayer m).starProjection v∈tests:=by
  cases hv with
  | @normal n f h j=>
    rw [normal_split n j f,map_add,map_smul]
    exact tests.add_mem (single_layer_projection m _ (top_layer h j) (top_test h j))
      (tests.smul_mem _ (single_layer_projection m _ (derivative_layer h j) (Submodule.subset_span (ValidTest.derivative h j))))
  | derivative h j=>exact single_layer_projection m _ (derivative_layer h j) (Submodule.subset_span (ValidTest.derivative h j))
  | trace h=>exact single_layer_projection m _ (trace_layer h) (Submodule.subset_span (ValidTest.trace h))
  | anti h i j=>exact single_layer_projection m _ (anti_layer h i j) (Submodule.subset_span (ValidTest.anti h i j))
theorem projection_tests (m:ℕ) (v:HT) (hv:v∈tests):(tensorLayer m).starProjection v∈tests:=by
  have E:tests ≤ tests.comap (tensorLayer m).starProjection.toLinearMap:=by
    apply Submodule.span_le.mpr
    intro w hw
    exact valid_projection m hw
  exact E hv
theorem weak_core_complete:
    (⨆n:ℕ,tensorLayer n⊓weakTT).topologicalClosure=weakTT:=
  D4FluxWeakTTClosedSpectralSpan.complete tensorLayer tests tensor_total projection_tests
end D4FluxActualTensorWeakTests
#print axioms AdS4CFT3.D4FluxActualTensorWeakTests.weak_core_complete
