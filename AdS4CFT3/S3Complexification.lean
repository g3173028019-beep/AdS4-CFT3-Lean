import AdS4CFT3.S3ActualComplete
import Mathlib.Algebra.MvPolynomial.Funext
/-! # Real-form uniqueness: polynomial identities on quaternions extend to complex 2×2 matrices
No algebraic-geometric density hypothesis is imported. The real-coordinate grid
is infinite in each of four variables, and the complexified Pauli coordinate
substitution has an explicit inverse. -/
noncomputable section
namespace AdS4CFT3.OneLoop.MatrixModes
open MvPolynomial AdS4CFT3.OneLoop.Frame Complex
abbrev MP := MvPolynomial (Fin 4) ℂ
def pauli {A:Type*} [CommRing A] (i:A) (x:Fin 4 → A) : Fin 4 → A :=
  ![x 0-i*x 3,-i*x 1-x 2,-i*x 1+x 2,x 0+i*x 3]
def pauliInv (a:Fin 4→ℂ) : Fin 4 → ℂ :=
  ![(a 0+a 3)/2,I*(a 1+a 2)/2,(a 2-a 1)/2,I*(a 0-a 3)/2]
theorem pauli_inv (z:Fin 4→ℂ) : pauli I (pauliInv z)=z := by
  funext j;fin_cases j <;> simp [pauli,pauliInv] <;> ring_nf <;> simp [I_sq] <;> ring
def fundamental (q:H) : Fin 4 → ℂ :=
  ![aCL 1 0 q,bCL 1 0 q,aCL 0 1 q,bCL 0 1 q]
theorem pauli_quat (x:Fin 4→ℝ) :
    pauli I (fun i => (x i:ℂ))=fundamental ⟨x 0,x 1,x 2,x 3⟩ := by
  have af (z w:ℂ) (q:H) : aCL z w q=z*((q.re:ℂ)-I*q.imK)+w*(-I*q.imI+q.imJ):=rfl
  have bf (z w:ℂ) (q:H) : bCL z w q=z*(-I*q.imI-q.imJ)+w*((q.re:ℂ)+I*q.imK):=rfl
  funext i;fin_cases i <;> simp [pauli,fundamental,af,bf]
def transform : MP →ₐ[ℂ] MP := aeval (pauli (C I) X)
theorem transformed_value (x:Fin 4→ℂ) (f:MP) :
    eval x (transform f)=eval (pauli I x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [transform]
  | add a b ha hb => simp [ha,hb]
  | mul_X p i h =>
    rw [map_mul,map_mul,map_mul,h]
    have hx: transform (X i)=pauli (C I) X i:=aeval_X .. 
    rw [hx,eval_X]
    fin_cases i <;> simp [pauli]
theorem extend_from_real_form (P : MP) (h : ∀ q:H,eval (fundamental q) P=0) : P=0 := by
  have rect : transform P=0 := by
    apply MvPolynomial.funext_set (fun _:Fin 4 => Set.range ((↑):ℝ→ℂ))
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro x hx
    have hh (i:Fin 4) : ∃a:ℝ,(a:ℂ)=x i:=hx i (Set.mem_univ _)
    choose t ht using hh
    have ex : x=(fun i => (t i:ℂ)):=funext fun i => (ht i).symm
    rw [map_zero,transformed_value,ex,pauli_quat]
    exact h _
  apply MvPolynomial.funext;intro z
  have hz:=congrArg (eval (pauliInv z)) rect
  simpa [transformed_value,pauli_inv] using hz
theorem quaternion_radial (q:H) : ∃ u:S3,q=‖q‖ • u.val := by
  by_cases he:q=0
  · refine ⟨⟨1,mem_sphere_zero_iff_norm.mpr (norm_one)⟩,?_⟩;simp [he]
  · have hn : ‖q‖≠0:=norm_ne_zero_iff.mpr he
    let u:H:=‖q‖⁻¹ • q
    have hu : ‖u‖=1:=by simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg q),hn]
    refine ⟨⟨u,mem_sphere_zero_iff_norm.mpr hu⟩,?_⟩
    simp [u,smul_smul,hn]
theorem fundamental_scale (t:ℝ) (q:H) (i:Fin 4) :
    fundamental (t • q) i=(t:ℂ)*fundamental q i := by
  have hm (f:H→L[ℝ]ℂ) : f (t • q)=(t:ℂ)*f q := by rw [map_smul];rfl
  fin_cases i <;> exact hm _
#print axioms extend_from_real_form
end AdS4CFT3.OneLoop.MatrixModes
