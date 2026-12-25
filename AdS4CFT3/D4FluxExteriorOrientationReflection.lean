import AdS4CFT3.D4FluxActualExteriorGradeParity

/-! # True exterior reflection reverses ambient Hodge helicity

Reflecting the first of the eight orthonormal covectors multiplies
an actual exterior wedge by −1 exactly when its index set contains
that covector. Creation and contraction both transform with the
same reflected-coordinate sign. The Hodge complement contains
the first covector if and only if the original does not; hence
this genuine orthogonal reflection anticommutes with Hodge star.
Its tensor extension to reflected polynomial coordinates will
interchange the two complete helicity kernels. -/
noncomputable section
namespace AdS4CFT3.D4FluxExteriorOrientationReflection
open D4FluxAmbientFormOscillator (Axis End)
open D4FluxActualAmbientExteriorForms (A wA cA)
open D4FluxActualAmbientHodgeStar (S exbasis complement hodgeA hodge_basis mem_complement)
open D4FluxActualExteriorBasisCreation (creation_in creation_out contraction_absent contraction_present)
open D4FluxActualExteriorGradeParity (numberA number_basis)

def axisSign (i:Axis):ℂ:=if i=0 then -1 else 1
def formSign (s:S):ℂ:=if (0:Axis)∈s then -1 else 1
def reflectionA:End A:=exbasis.constr ℂ fun s=>formSign s • exbasis s

theorem axis_square (i:Axis):axisSign i*axisSign i=1:=by by_cases H:i=0 <;>norm_num [axisSign,H]
theorem form_square (s:S):formSign s*formSign s=1:=by by_cases H:(0:Axis)∈s <;>norm_num [formSign,H]
theorem reflection_basis (s:S):reflectionA (exbasis s)=formSign s • exbasis s:=
  Module.Basis.constr_basis _ _ _ _
theorem sign_insert {i:Axis} {s:S} (hi:i∉s):formSign (insert i s)=axisSign i*formSign s:=by
  by_cases H:i=0
  · subst i;simp [formSign,axisSign,hi]
  · simp [formSign,axisSign,H,Ne.symm H]
theorem sign_erase {i:Axis} {s:S} (hi:i∈s):formSign (s.erase i)=axisSign i*formSign s:=by
  have E:=sign_insert (Finset.notMem_erase (a:=i) (s:=s))
  rw [Finset.insert_erase hi] at E
  calc
    _=(axisSign i*axisSign i)*formSign (s.erase i):=by rw [axis_square,one_mul]
    _=axisSign i*formSign s:=by rw [mul_assoc,←E]
theorem sign_complement (s:S):formSign (complement s)= -formSign s:=by
  by_cases H:(0:Axis)∈s <;>simp [formSign,mem_complement,H]
theorem reflection_involutive (a:A):reflectionA (reflectionA a)=a:=by
  have E:reflectionA.comp reflectionA=LinearMap.id:=by
    apply exbasis.ext
    intro s
    simp only [LinearMap.comp_apply,LinearMap.id_apply,reflection_basis,map_smul,smul_smul,form_square,one_smul]
  exact DFunLike.congr_fun E a
theorem reflect_wedge (i:Axis) (a:A):
    reflectionA (wA i a)=axisSign i • wA i (reflectionA a):=by
  have E:reflectionA.comp (wA i)=axisSign i • ((wA i).comp reflectionA):=by
    apply exbasis.ext
    intro s
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,reflection_basis,map_smul]
    by_cases H:i∈s
    · rw [creation_in i s H,map_zero,smul_zero,smul_zero]
    · rw [creation_out i s H,map_smul,reflection_basis,sign_insert H]
      simp only [smul_smul]
      congr 1
      ring
  exact DFunLike.congr_fun E a
theorem reflect_contract (i:Axis) (a:A):
    reflectionA (cA i a)=axisSign i • cA i (reflectionA a):=by
  have E:reflectionA.comp (cA i)=axisSign i • ((cA i).comp reflectionA):=by
    apply exbasis.ext
    intro s
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,reflection_basis,map_smul]
    by_cases H:i∈s
    · rw [contraction_present i s H,map_smul,reflection_basis,sign_erase H]
      simp only [smul_smul]
      congr 1
      ring
    · rw [contraction_absent i s H,map_zero,smul_zero,smul_zero]
  exact DFunLike.congr_fun E a
theorem reflect_number (a:A):reflectionA (numberA a)=numberA (reflectionA a):=by
  have E:reflectionA.comp numberA=numberA.comp reflectionA:=by
    apply exbasis.ext
    intro s
    simp only [LinearMap.comp_apply,number_basis,reflection_basis,map_smul,smul_smul,mul_comm]
  exact DFunLike.congr_fun E a
theorem reflect_hodge (a:A):reflectionA (hodgeA a)= -hodgeA (reflectionA a):=by
  have E:reflectionA.comp hodgeA= -(hodgeA.comp reflectionA):=by
    apply exbasis.ext
    intro s
    simp only [LinearMap.comp_apply,LinearMap.neg_apply,hodge_basis,reflection_basis,map_smul,
      sign_complement,smul_smul,mul_neg,neg_smul]
    rw [smul_neg,smul_smul,mul_comm (D4FluxActualAmbientHodgeStar.sign s) (formSign s)]
  exact DFunLike.congr_fun E a
end D4FluxExteriorOrientationReflection
#print axioms AdS4CFT3.D4FluxExteriorOrientationReflection.reflect_wedge
#print axioms AdS4CFT3.D4FluxExteriorOrientationReflection.reflect_contract
#print axioms AdS4CFT3.D4FluxExteriorOrientationReflection.reflect_hodge
