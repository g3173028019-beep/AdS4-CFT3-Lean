import AdS4CFT3.MellinOddKKAllDepthNormalizedPhysicalSpectrum
/-!
# Finite exact Neumann inverse of the genuine inward Ward triangle

Each application of the original ancestor operator decreases
radial depth strictly while allowing only the genuine finite
upward spin displacement. Thus it is nilpotent at each fixed
depth, even though the full spin lattice is infinite. The
original physical normalized primary is an exact finite
alternating sum of repeated ancestor contractions, terminating
at depth q. There is no convergence or analyticity assumption
and no approximation to the finite physical Ward support.
-/
namespace AdS4CFT3.MellinOddKKFiniteAncestorInverse
open Finset
noncomputable section

def applyAncestor (W:ℕ→ℕ→ℕ→ℕ→ℚ) (f:ℕ→ℕ→ℚ) (q l:ℕ):ℚ:=
    ∑i:Fin q,∑k∈range (q-i.val+1),W q l i.val k*f i.val (l+k)

def iterate (W:ℕ→ℕ→ℕ→ℕ→ℚ) (f:ℕ→ℕ→ℚ):ℕ→ℕ→ℕ→ℚ
  | 0=>f
  | n+1=>applyAncestor W (iterate W f n)

theorem nilpotent (W:ℕ→ℕ→ℕ→ℕ→ℚ) (f:ℕ→ℕ→ℚ) (n q l:ℕ) (N:q<n):
    iterate W f n q l=0:=by
  induction n generalizing q l with
  | zero=>omega
  | succ n IH=>
    rw [iterate]
    unfold applyAncestor
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro k _
    rw [IH i.val (l+k) (by have:=i.isLt;omega),mul_zero]

theorem iterate_relation (W:ℕ→ℕ→ℕ→ℕ→ℚ) (f g:ℕ→ℕ→ℚ)
    (E:∀q l,g q l=f q l-applyAncestor W g q l) (n q l:ℕ):
    iterate W g n q l=iterate W f n q l-iterate W g (n+1) q l:=by
  induction n generalizing q l with
  | zero=>exact E q l
  | succ n IH=>
    change applyAncestor W (iterate W g n) q l=
      applyAncestor W (iterate W f n) q l-applyAncestor W (iterate W g (n+1)) q l
    unfold applyAncestor
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [IH i.val (l+k),mul_sub]

theorem finite_expansion (W:ℕ→ℕ→ℕ→ℕ→ℚ) (f g:ℕ→ℕ→ℚ)
    (E:∀q l,g q l=f q l-applyAncestor W g q l) (N q l:ℕ):
    g q l=(∑n∈range N,(-1:ℚ)^n*iterate W f n q l)+
      (-1:ℚ)^N*iterate W g N q l:=by
  induction N with
  | zero=>simp [iterate]
  | succ N IH=>
    rw [sum_range_succ,pow_succ]
    nth_rw 1 [iterate_relation W f g E N q l] at IH
    linear_combination IH

def exactInverse (W:ℕ→ℕ→ℕ→ℕ→ℚ) (f:ℕ→ℕ→ℚ) (q l:ℕ):ℚ:=
  ∑n∈range (q+1),(-1:ℚ)^n*iterate W f n q l

theorem solves (W:ℕ→ℕ→ℕ→ℕ→ℚ) (f g:ℕ→ℕ→ℚ)
    (E:∀q l,g q l=f q l-applyAncestor W g q l) (q l:ℕ):
    g q l=exactInverse W f q l:=by
  rw [finite_expansion W f g E (q+1) q l,nilpotent W g (q+1) q l (by omega),mul_zero,add_zero]
  rfl

#print axioms solves
end
end AdS4CFT3.MellinOddKKFiniteAncestorInverse
