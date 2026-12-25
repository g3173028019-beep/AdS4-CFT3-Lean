import AdS4CFT3.D4FluxActualTensorPolynomialTT
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign

/-! # Actual alternating four-slot coordinate uniqueness

Adjacent antisymmetry of a four-index tensor implies every
transposition law and hence the full alternating permutation
law on actual coordinate tuples. Every repeated-axis
coefficient vanishes. A distinct-axis tuple can be sorted
by an actual permutation of four entries, so the tensor is
uniquely determined by its values on the increasing ordered
four-axis subsets. This is the injective half of the true
degree-four exterior coordinate rank. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualAlternatingFourCoordinates
open D4FluxAmbientFormOscillator (Axis)
abbrev Four:=Axis→Axis→Axis→Axis→ℂ
def alternating (W:Four):Prop:=
  (∀i a j b,W i a j b= -W a i j b)∧
  (∀i a j b,W i a j b= -W i j a b)∧
  (∀i a j b,W i a j b= -W i a b j)
def eval (W:Four) (f:Fin 4→Axis):ℂ:=W (f 0) (f 1) (f 2) (f 3)
theorem swap02 {W:Four} (h:alternating W) (i a j b:Axis):
    W j a i b= -W i a j b:=by
  rw [h.1 j a i b,h.2.1 a j i b,h.1 a i j b]
  ring
theorem swap03 {W:Four} (h:alternating W) (i a j b:Axis):
    W b a j i= -W i a j b:=by
  rw [h.1 b a j i,h.2.1 a b j i,h.2.2 a j b i,h.2.1 a j i b,h.1 a i j b]
  ring
theorem swap13 {W:Four} (h:alternating W) (i a j b:Axis):
    W i b j a= -W i a j b:=by
  rw [h.2.1 i b j a,h.2.2 i j b a,h.2.1 i j a b]
  ring
theorem eval_swap {W:Four} (h:alternating W) (f:Fin 4→Axis) (i j:Fin 4) (hne:i≠j):
    eval W (f ∘ Equiv.swap i j)= -eval W f:=by
  fin_cases i <;>fin_cases j <;>simp [eval,Equiv.swap_apply_def] at *
  all_goals first | contradiction | exact h.1 _ _ _ _ | exact h.2.1 _ _ _ _ |
    exact h.2.2 _ _ _ _ | exact swap02 h _ _ _ _ | exact swap03 h _ _ _ _ |
    exact swap13 h _ _ _ _
theorem eval_perm_zero {W:Four} (h:alternating W) (f:Fin 4→Axis) (σ:Equiv.Perm (Fin 4)):
    eval W (f∘σ)=0↔eval W f=0:=by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one=>simp
  | mul_swap s i j hne IH=>
    rw [show f∘(s * Equiv.swap i j)= (f∘s)∘Equiv.swap i j from rfl,eval_swap h _ _ _ hne,neg_eq_zero,IH]
theorem duplicate_zero {W:Four} (h:alternating W) (f:Fin 4→Axis) {i j:Fin 4} (hne:i≠j)
    (he:f i=f j):eval W f=0:=by
  have E:f∘Equiv.swap i j=f:=by
    funext a
    simp only [Function.comp_apply,Equiv.swap_apply_def]
    split_ifs <;>subst_vars <;>simp [he,he.symm]
  have K:=eval_swap h f i j hne
  rw [E] at K
  linear_combination K/2

abbrev Quad:=Set.powersetCard Axis 4
def ordered (s:Quad):Fin 4→Axis:=s.1.orderEmbOfFin s.2
def read4 (W:Four) (s:Quad):ℂ:=eval W (ordered s)
theorem read4_injective_zero {W:Four} (h:alternating W) (hz:∀s:Quad,read4 W s=0):W=0:=by
  have H (f:Fin 4→Axis):eval W f=0:=by
    by_cases hi:Function.Injective f
    · let σ:=Tuple.sort f
      let g:=f∘σ
      have hg:StrictMono g:=(Tuple.monotone_sort f).strictMono_of_injective
        (hi.comp σ.injective)
      let s:Finset Axis:=Finset.univ.image g
      have S:s.card=4:=by rw [Finset.card_image_of_injective _ hg.injective,Fintype.card_fin]
      have E:g=ordered ⟨s,S⟩:=Finset.orderEmbOfFin_unique S
        (fun x=>Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩) hg
      exact (eval_perm_zero h f σ).mp (by change eval W g=0;rw [E];exact hz ⟨s,S⟩)
    · rw [Function.Injective] at hi
      push_neg at hi
      obtain ⟨i,j,E,N⟩:=hi
      exact duplicate_zero h f N E
  funext i a j b
  have E:=H ![i,a,j,b]
  exact E
end D4FluxActualAlternatingFourCoordinates
#print axioms AdS4CFT3.D4FluxActualAlternatingFourCoordinates.read4_injective_zero
