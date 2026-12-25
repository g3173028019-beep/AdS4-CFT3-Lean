import AdS4CFT3.D4FluxActualCartanFockMismatchCount
import AdS4CFT3.D4FluxActualCartanVectorNullTangency

/-! # Exact vector-slot shifts of the ordinary minimum-degree Cartan data

A genuine null vector slot shifts the full doubled Spin
character by +2 or -2 in exactly one plane. For an odd q
the shift away from zero increases the minimum ordinary
orbital degree by one and preserves the sign-pattern
chirality. The shift toward zero decreases that degree
by one when |q_a|≥3; if |q_a|=1 it reverses that one
sign while preserving the minimum degree. These are
the exact algebraic shifts of the original eight
genuine vector slots.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanVectorWeightMinimum
open D4FluxActualCartanFockMismatchCount (baseDegree positivePattern referenceChirality)
open D4FluxActualCartanSpinScalarComponents (allOdd)
open D4FluxActualCartanVectorNullTangency (shiftedVector)
open D4FluxActualCartanOrbitalOccupations (actual_plane_slots)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def localDegree (x:ℤ):ℕ:=(x.natAbs-1)/2

def replaceWeight (q:Fin 4→ℤ) (a:Fin 4) (r:ℤ):Fin 4→ℤ:=fun b=>if b=a then r else q b

theorem local_shift (q:Fin 4→ℤ) (a:Fin 4):
    shiftedVector q (evenAxis a)=replaceWeight q a (q a-2)∧
    shiftedVector q (oddAxis a)=replaceWeight q a (q a+2):=by
  have E:∀a b:Fin 4,evenAxis a=evenAxis b↔a=b:=by decide
  have G:∀a b:Fin 4,oddAxis a=oddAxis b↔a=b:=by decide
  have F:∀a b:Fin 4,evenAxis a≠oddAxis b:=by decide
  constructor <;>funext b
  · unfold shiftedVector replaceWeight
    rw [actual_plane_slots,E]
    by_cases H:b=a
    · subst b;simp
    · simp [H,Ne.symm H,F]
  · unfold shiftedVector replaceWeight
    rw [actual_plane_slots,G]
    by_cases H:b=a
    · subst b;simp [Ne.symm (F a a)]
    · simp [H,Ne.symm H,Ne.symm (F b a)]

theorem replace_all_odd {q:Fin 4→ℤ} (Q:allOdd q) (a:Fin 4) (x:ℤ) (E:x%2=1):
    allOdd (replaceWeight q a x):=by
  intro b
  by_cases N:b=a
  · simp [replaceWeight,N,E]
  · simp [replaceWeight,N,Q b]

theorem replace_degree_add (q:Fin 4→ℤ) (a:Fin 4) (x:ℤ):
    baseDegree (replaceWeight q a x)+localDegree (q a)=baseDegree q+localDegree x:=by
  unfold baseDegree
  change (∑b:Fin 4,localDegree (replaceWeight q a x b))+localDegree (q a)=
    (∑b:Fin 4,localDegree (q b))+localDegree x
  have A:(a:Fin 4)∈(Finset.univ:Finset (Fin 4)):=Finset.mem_univ _
  rw [←Finset.sum_erase_add _ _ A,←Finset.sum_erase_add _ _ A]
  have E:(∑b∈(Finset.univ:Finset (Fin 4)).erase a,localDegree (replaceWeight q a x b))=
      ∑b∈(Finset.univ:Finset (Fin 4)).erase a,localDegree (q b):=by
    apply Finset.sum_congr rfl
    intro b H
    simp [replaceWeight,(Finset.mem_erase.mp H).1]
  rw [E]
  simp [replaceWeight]
  omega

theorem reference_same_replace (q:Fin 4→ℤ) (a:Fin 4) (r:ℤ)
    (H:(0<r)↔0<q a):
    referenceChirality (positivePattern (replaceWeight q a r))=referenceChirality (positivePattern q):=by
  congr 1
  funext b
  unfold positivePattern replaceWeight
  by_cases W:b=a
  · subst b;simp only [if_true]
    exact decide_congr H
  · simp [W]

theorem reference_flip_replace (q:Fin 4→ℤ) (a:Fin 4) (r:ℤ)
    (H:(0<r)↔¬0<q a):
    referenceChirality (positivePattern (replaceWeight q a r))=!referenceChirality (positivePattern q):=by
  have E:positivePattern (replaceWeight q a r)=fun b=>if b=a then !positivePattern q b else positivePattern q b:=by
    funext b
    by_cases W:b=a
    · subst b
      simp only [replaceWeight,if_true,positivePattern]
      by_cases P:0<q a
      · have R:¬0<r:=fun Z=>H.mp Z P
        simp [P,R]
      · have R:0<r:=H.mpr P
        simp [P,R]
    · simp [replaceWeight,positivePattern,W]
  rw [E]
  exact (show ∀(w:Fin 4→Bool)(a:Fin 4),
    referenceChirality (fun b=>if b=a then !w b else w b)=!referenceChirality w by decide) _ _

end D4FluxActualCartanVectorWeightMinimum
#print axioms AdS4CFT3.D4FluxActualCartanVectorWeightMinimum.replace_degree_add
