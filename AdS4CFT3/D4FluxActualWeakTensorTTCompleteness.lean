import AdS4CFT3.D4FluxActualTensorTestAdjoints

/-! # Complete true transverse-traceless polynomial layers in the actual weak tensor L² space

The weak test constraints are not merely necessary. The full
scalar harmonic span is dense in actual Haar L². The checked
normal, trace and transpose adjoints therefore force the
restrictions of the corresponding polynomial constraints of
any homogeneous tensor harmonic to vanish. These constraints
remain homogeneous (degree n+1 for the normal contraction,
degree n for trace/antisymmetry). True homogeneous restriction
injectivity forces them to vanish as ambient polynomials.
Ambient divergence then vanishes automatically. Conversely each
actual TT homogeneous harmonic lies in the weak annihilator by
the checked projected-gradient adjoint. Thus the weak tensor
spectral span is exactly the genuine TT layers; degrees 0 and 1
are absent, independently of an external KK counting theorem. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualWeakTensorTTCompleteness
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (Axis degree euler)
open D4FluxActualAmbientExteriorForms (P actual)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorHaarHarmonicLayers
open D4FluxActualTensorWeakTests
open D4FluxActualTensorTestAdjoints
open D4FluxActualHaarHarmonicOrthogonality (layer total_layers)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open MvPolynomial
open scoped InnerProductSpace

theorem scalar_annihilator (g:P) (h:∀(n:ℕ) (f:P),scalarHarmonic n f→
    inner ℂ (scalarRep f) (scalarRep g)=0):scalarRep g=0:=by
  apply D4FluxWeakSpectralExhaustion.dense_annihilator (layer 0) (total_layers 0) (scalarRep g)
  intro n v hv
  obtain ⟨f,hf,rfl⟩:=(scalarHaar_rep n v).mp hv
  exact h n f hf

theorem scalarEuler_X_mul {n:ℕ} {f:P} (h:scalarEuler f=(n:ℂ) • f) (a:Axis):
    scalarEuler (X a*f)=((n+1:ℕ):ℂ) • (X a*f):=by
  apply scalarEmbed_inj
  rw [←scalarEmbed_euler,map_smul,←scalarEmbed_X,D4FluxAmbientFormGradeShift.euler_x,
    scalarEmbed_euler,h,map_smul,map_smul,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
theorem normal_hom {n:ℕ} {T:Field} (h:tensorHarmonic n T) (j:Axis):
    scalarEuler (normal T j)=((n+1:ℕ):ℂ) • normal T j:=by
  have E (a:Axis):scalarEuler (X a*T (a,j))=((n+1:ℕ):ℂ) • (X a*T (a,j)):=
    scalarEuler_X_mul (h (a,j)).1 a
  have S (F:Axis→P):scalarEuler (∑a:Axis,F a)=∑a:Axis,scalarEuler (F a):=by
    simp only [scalarEuler,map_sum,Finset.mul_sum]
    exact Finset.sum_comm
  rw [normal,S,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _=>E i)
theorem trace_hom {n:ℕ} {T:Field} (h:tensorHarmonic n T):
    scalarEuler (traceField T)=(n:ℂ) • traceField T:=by
  have S (F:Axis→P):scalarEuler (∑a:Axis,F a)=∑a:Axis,scalarEuler (F a):=by
    simp only [scalarEuler,map_sum,Finset.mul_sum]; exact Finset.sum_comm
  rw [traceField,S,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _=>(h (i,i)).1)
theorem anti_hom {n:ℕ} {T:Field} (h:tensorHarmonic n T) (i j:Axis):
    scalarEuler (T (i,j)-T (j,i))=(n:ℂ) • (T (i,j)-T (j,i)):=by
  have E:scalarEuler (T (i,j)-T (j,i))=scalarEuler (T (i,j))-scalarEuler (T (j,i)):=by
    simp [scalarEuler,map_sub,mul_sub,Finset.sum_sub_distrib]
  rw [E,(h (i,j)).1,(h (j,i)).1,smul_sub]
theorem homogeneous_restriction_zero {n:ℕ} {f:P} (h:scalarEuler f=(n:ℂ) • f) (E:scalarRep f=0):f=0:=by
  apply scalarRep_injective_hom h (g:=0) (by simp [scalarEuler])
  simpa using E
theorem weak_nec {n:ℕ} {T:Field} (h:tensorHarmonic n T) (hw:tensorRep T∈weakTT):
    tensorTT n T:=by
  refine ⟨h,?_,?_,?_⟩
  · intro i j
    apply sub_eq_zero.mp
    apply homogeneous_restriction_zero (anti_hom h i j)
    apply scalar_annihilator
    intro m f hf
    rw [←anti_pair]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (ValidTest.anti hf i j)) hw
  · apply homogeneous_restriction_zero (trace_hom h)
    apply scalar_annihilator
    intro m f hf
    rw [←trace_pair]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (ValidTest.trace hf)) hw
  · intro j
    apply homogeneous_restriction_zero (normal_hom h j)
    apply scalar_annihilator
    intro m f hf
    rw [←normal_pair]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (ValidTest.normal hf j)) hw

def physical (n:ℕ):Submodule ℂ HT:=tensorLayer n⊓weakTT
theorem physical_mem_iff (n:ℕ) (v:HT):v∈physical n↔∃T:Field,tensorTT n T∧tensorRep T=v:=by
  constructor
  · rintro ⟨h,hW⟩
    obtain ⟨T,hT,rfl⟩:=(tensorLayer_rep n v).mp h
    exact ⟨T,weak_nec hT hW,rfl⟩
  · rintro ⟨T,hT,rfl⟩
    exact ⟨(tensorLayer_rep _ _).mpr ⟨T,hT.1,rfl⟩,tt_weak hT⟩
theorem physical_low_zero (n:ℕ) (h:n < 2):physical n=⊥:=by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨T,hT,rfl⟩:=(physical_mem_iff n v).mp hv
  have E:T=0:=by
    interval_cases n
    · exact tt_degree_zero hT
    · exact tt_degree_one hT
  rw [E,map_zero]
theorem physical_complete:(⨆n:ℕ,physical (n+2)).topologicalClosure=weakTT:=by
  have E:(⨆n:ℕ,physical (n+2))=(⨆n:ℕ,physical n):=by
    apply le_antisymm
    · exact iSup_le fun n=>le_iSup physical (n+2)
    · apply iSup_le
      intro n
      by_cases h:n<2
      · rw [physical_low_zero _ h];exact bot_le
      · obtain ⟨m,rfl⟩:∃m:ℕ,n=m+2:=⟨n-2,by omega⟩
        exact le_iSup (fun m=>physical (m+2)) m
  rw [E]
  exact weak_core_complete
theorem physical_orthogonal {n m:ℕ} (h:n≠m) {v w:HT} (hv:v∈physical n) (hw:w∈physical m):
    inner ℂ v w=0:=tensor_layers_orthogonal h hv.1 hw.1
end D4FluxActualWeakTensorTTCompleteness
#print axioms AdS4CFT3.D4FluxActualWeakTensorTTCompleteness.physical_complete
