import AdS4CFT3.TwistedABJMActualPrincipalBranchInjectivity

/-! # Actual normalized Bethe logarithms on every regular phase sector

The normalized four-letter logarithm is well-defined at
every original regular ratio, including phase walls. Its
exponential is the exact rational matter score, not an
approximation by the principal angular strip. Compared to
the principal logarithm of the whole matter factor, its
integer winding correction belongs to [-2,2]. This is
the global finite edge branch alphabet for the actual
Bethe row labels; there is no assumption of a common
oriented strip or a pole-free derivative across a wall.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualAllPhaseEdgeLog (Y:Flavors) (r:ℂ):ℂ:=
  Complex.log (normalizedMatterFactor Y r 2)+Complex.log (normalizedMatterFactor Y r 3)-
    Complex.log (normalizedMatterFactor Y r 0)-Complex.log (normalizedMatterFactor Y r 1)

theorem actual_all_phase_edge_log_exp (Y:Flavors)(r:ℂ)(ny:∀a,Y a≠0)(R:regular Y r):
    Complex.exp (actualAllPhaseEdgeLog Y r)=matter Y r:=by
  have E:=actual_normalized_matter_factor_nonzero Y r ny R
  unfold actualAllPhaseEdgeLog
  rw [Complex.exp_sub,Complex.exp_sub,Complex.exp_add,Complex.exp_log (E 2),Complex.exp_log (E 3),
    Complex.exp_log (E 0),Complex.exp_log (E 1),actual_normalized_matter_factorization Y r ny]
  ring

theorem actual_all_phase_edge_log_nonzero (Y:Flavors)(r:ℂ)(ny:∀a,Y a≠0)(R:regular Y r):
    matter Y r≠0:=by
  rw [←actual_all_phase_edge_log_exp Y r ny R]
  exact Complex.exp_ne_zero _

theorem actual_all_phase_edge_log_im_bounds(Y:Flavors)(r:ℂ):
    -4*Real.pi<(actualAllPhaseEdgeLog Y r).im∧(actualAllPhaseEdgeLog Y r).im<4*Real.pi:=by
  let a:=fun i:Fin 4=>Complex.log (normalizedMatterFactor Y r i)
  have A(i:Fin 4): -Real.pi<(a i).im:=Complex.neg_pi_lt_log_im _
  have B(i:Fin 4):(a i).im≤Real.pi:=Complex.log_im_le_pi _
  change -4*Real.pi<(a 2+a 3-a 0-a 1).im∧(a 2+a 3-a 0-a 1).im<4*Real.pi
  simp only [Complex.add_im,Complex.sub_im]
  constructor <;>linarith [A 0,A 1,A 2,A 3,B 0,B 1,B 2,B 3]

theorem actual_all_phase_edge_log_branch(Y:Flavors)(r:ℂ)(ny:∀a,Y a≠0)(R:regular Y r):
    ∃m:ℤ,-2≤m∧m≤2∧actualAllPhaseEdgeLog Y r=
      Complex.log (matter Y r)+(m:ℂ)*(2*(Real.pi:ℂ)*I):=by
  have M:=actual_all_phase_edge_log_nonzero Y r ny R
  have E:Complex.exp (actualAllPhaseEdgeLog Y r-Complex.log (matter Y r))=1:=by
    rw [Complex.exp_sub,actual_all_phase_edge_log_exp Y r ny R,Complex.exp_log M,div_self M]
  obtain ⟨m,H⟩:=Complex.exp_eq_one_iff.mp E
  have J:=congrArg Complex.im H
  simp only [Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,
    add_zero,mul_one] at J
  norm_num at J
  obtain ⟨A,B⟩:=actual_all_phase_edge_log_im_bounds Y r
  have P:=Complex.neg_pi_lt_log_im (matter Y r)
  have Q:=Complex.log_im_le_pi (matter Y r)
  have lo: -3<(m:ℝ):=by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]
  have hi:(m:ℝ)<3:=by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]
  have l:(-3:ℤ)<m:=by exact_mod_cast lo
  have u:m<3:=by exact_mod_cast hi
  refine ⟨m,by omega,by omega,?_⟩
  linear_combination H

theorem actual_all_phase_edge_log_eq_principal(θ:Fin 4→ℝ)(s:ℂ):
    actualAllPhaseEdgeLog (actualPhysicalAngleFugacity θ) (Complex.exp s)=actualPrincipalLogEdge θ s:=by
  unfold actualAllPhaseEdgeLog actualPrincipalLogEdge normalizedMatterFactor
  simp only [actual_principal_log_letter_normalized]

def actualAllPhaseCanonicalLog (z:CoeffPoint N):CoeffPoint N:=fun u=>Complex.log (z u)

def actualAllPhaseLogEdges (Y:Flavors)(z:CoeffPoint N)(i j:Fin N):ℂ:=
  actualAllPhaseEdgeLog Y (upperTuple z j/lowerTuple z i)

def actualAllPhaseCanonicalLabel (k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N)
    (n:CoeffIndex N→ℤ):Prop:=
  (∀i,actualLowerUnwrappedBetheRow k (lowerTuple (actualAllPhaseCanonicalLog z))
      (actualAllPhaseLogEdges Y z) i=(n (.inl i):ℂ)*(2*(Real.pi:ℂ)*I))∧
  (∀j,actualUpperUnwrappedBetheRow k (Complex.log τ) (upperTuple (actualAllPhaseCanonicalLog z))
      (actualAllPhaseLogEdges Y z) j=(n (.inr j):ℂ)*(2*(Real.pi:ℂ)*I))

theorem actual_all_phase_canonical_label_exists (nt:τ≠0)(ny:∀a,Y a≠0)
    {z:CoeffPoint N}(V:OriginalRegularVacuum k τ Y z):
    ∃n:CoeffIndex N→ℤ,actualAllPhaseCanonicalLabel k τ Y z n:=by
  obtain ⟨_,_,R,S⟩:=V
  let w:=actualAllPhaseCanonicalLog z
  obtain ⟨l,u,L,U,_⟩:=actual_log_bethe_integers_exist S (lowerTuple w) (upperTuple w)
    (actualAllPhaseLogEdges Y z) (fun i=>Complex.exp_log (R.1 i))
    (fun j=>Complex.exp_log (R.2.1 j))
    (fun i j=>actual_all_phase_edge_log_exp Y _ ny (R.2.2 i j)) (Complex.exp_log nt)
  exact ⟨Sum.elim l u,L,U⟩

theorem actual_all_phase_canonical_label_unique
    {z:CoeffPoint N}{n m:CoeffIndex N→ℤ}
    (L:actualAllPhaseCanonicalLabel k τ Y z n)(M:actualAllPhaseCanonicalLabel k τ Y z m):n=m:=by
  have C:(2*(Real.pi:ℂ)*I)≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  funext u
  cases u with
  | inl i=>
    have E:=mul_right_cancel₀ C ((L.1 i).symm.trans (M.1 i))
    exact_mod_cast E
  | inr j=>
    have E:=mul_right_cancel₀ C ((L.2 j).symm.trans (M.2 j))
    exact_mod_cast E

#print axioms actual_all_phase_edge_log_branch
#print axioms actual_all_phase_canonical_label_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
