import AdS4CFT3.D4FluxActualCartanPhaseLagrange
import AdS4CFT3.D4FluxActualTensorCartanReynolds

/-! # Exact joint four-plane continuous coefficient interpolation

Compose the four true one-plane phase Lagrange projections.
Each is a polynomial in an actual plane turn preserving its
original physical invariant submodule. The literal product
keeps exactly those original coefficients with all four
integer weights equal to the target tuple. Coefficients
already zero remain zero, even outside the finite box.
This is a distinct interpolation construction, not a
Reynolds phase matching calculation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanFourPhaseLagrange
open D4FluxActualCartanPhaseLagrange (box level projection projection_coeff projection_coeff_zero)
open D4FluxActualTensorCartanReynolds (FourCircle allPlanes allPlanes_mem)
open D4FluxActualFormCircleCharacter (phase angle)
variable {E:Type*} [AddCommGroup E] [Module ℂ E]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

def listProject (A:FourCircle E) (B:ℕ) (q:Fin 4→ℤ):List (Fin 4)→E→ₗ[ℂ]E
  | []=>LinearMap.id
  | a::l=>(projection (A.plane a) B (q a)).comp (listProject A B q l)

def fullProject (A:FourCircle E) (B:ℕ) (q:Fin 4→ℤ):E→ₗ[ℂ]E:=
  listProject A B q allPlanes

theorem list_coeff_zero (A:FourCircle E) (B:ℕ) (q w:Fin 4→ℤ) (c:E→ₗ[ℂ]ℂ)
    (D:∀a:Fin 4,∀v:E,c ((A.plane a).turn (angle (level B)) v)=phase (w a) (angle (level B))*c v)
    (l:List (Fin 4)) (v:E) (Z:c v=0):
    c (listProject A B q l v)=0:=by
  induction l with
  | nil=>exact Z
  | cons a l IH=>
    change c (projection (A.plane a) B (q a) (listProject A B q l v))=0
    exact projection_coeff_zero _ _ _ _ _ (D a) _ IH

theorem list_coeff_same (A:FourCircle E) (B:ℕ) (q:Fin 4→ℤ) (c:E→ₗ[ℂ]ℂ)
    (Q:∀a:Fin 4,q a∈box B)
    (D:∀a:Fin 4,∀v:E,c ((A.plane a).turn (angle (level B)) v)=phase (q a) (angle (level B))*c v)
    (l:List (Fin 4)) (v:E):
    c (listProject A B q l v)=c v:=by
  induction l with
  | nil=>rfl
  | cons a l IH=>
    change c (projection (A.plane a) B (q a) (listProject A B q l v))=c v
    rw [projection_coeff _ _ _ _ _ (Q a) (Q a) (D a),if_pos rfl,IH]

theorem list_coeff_other (A:FourCircle E) (B:ℕ) (q w:Fin 4→ℤ) (c:E→ₗ[ℂ]ℂ)
    (Q:∀a:Fin 4,q a∈box B) (W:∀a:Fin 4,w a∈box B)
    (D:∀a:Fin 4,∀v:E,c ((A.plane a).turn (angle (level B)) v)=phase (w a) (angle (level B))*c v)
    (l:List (Fin 4)) (b:Fin 4) (H:b∈l) (N:w b≠q b) (v:E):
    c (listProject A B q l v)=0:=by
  induction l with
  | nil=>simp at H
  | cons a l IH=>
    change c (projection (A.plane a) B (q a) (listProject A B q l v))=0
    rcases List.mem_cons.mp H with Z|Z
    · subst a
      rw [projection_coeff _ _ _ _ _ (Q b) (W b) (D b),if_neg N]
    · exact projection_coeff_zero _ _ _ _ _ (D a) _ (IH Z)

theorem full_coeff (A:FourCircle E) (B:ℕ) (q w:Fin 4→ℤ) (c:E→ₗ[ℂ]ℂ)
    (Q:∀a:Fin 4,q a∈box B) (W:∀a:Fin 4,w a∈box B)
    (D:∀a:Fin 4,∀v:E,c ((A.plane a).turn (angle (level B)) v)=phase (w a) (angle (level B))*c v)
    (v:E):c (fullProject A B q v)=if w=q then c v else 0:=by
  classical
  by_cases E:w=q
  · subst w
    rw [if_pos rfl]
    exact list_coeff_same A B q c Q D allPlanes v
  · rw [if_neg E]
    have H:∃b:Fin 4,w b≠q b:=by
      by_contra N
      push_neg at N
      exact E (funext N)
    obtain ⟨b,N⟩:=H
    exact list_coeff_other A B q w c Q W D allPlanes b (allPlanes_mem b) N v

theorem full_coeff_zero (A:FourCircle E) (B:ℕ) (q w:Fin 4→ℤ) (c:E→ₗ[ℂ]ℂ)
    (D:∀a:Fin 4,∀v:E,c ((A.plane a).turn (angle (level B)) v)=phase (w a) (angle (level B))*c v)
    (v:E) (Z:c v=0):c (fullProject A B q v)=0:=
  list_coeff_zero A B q w c D allPlanes v Z

end D4FluxActualCartanFourPhaseLagrange
#print axioms AdS4CFT3.D4FluxActualCartanFourPhaseLagrange.full_coeff
