import AdS4CFT3.TwistedABJMActualDeterminantWeylSourceResponse
/-! # Exact mixed ordered-vector-Weyl logarithmic rate

The actual ordered pair Weyl factor is 1−x_j/x_i for
j≠i and one on the diagonal. Its first logarithmic rate is
−L/(1−L) times relative source drift. Differentiation in
a second source direction contributes both the explicit
−L/(1−L)^2 times product of relative drifts and the term
−L/(1−L) times mixed relative acceleration. Every ordered
off-diagonal pair is retained in each node; no double
counting convention change or diagonal pole introduced. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N:ℕ}{x w v acc:Fin N→ℂ}

def actualVectorMixedEntryLogRate(x w v acc:Fin N→ℂ)(i j:Fin N):ℂ:=
  if j=i then 0 else
    -actualChiralSlopeRate (x j/x i) (w j-w i)*(v j-v i)-chiralSlope (x j/x i)*(acc j-acc i)

def actualVectorWeylMixedLogRate(x w v acc:Fin N→ℂ):ℂ:=
  ∑i:Fin N,∑j:Fin N,actualVectorMixedEntryLogRate x w v acc i j

theorem actual_vector_mixed_entry_rate_symm(x w v acc:Fin N→ℂ)(i j:Fin N):
    actualVectorMixedEntryLogRate x w v acc i j=actualVectorMixedEntryLogRate x v w acc i j:=by
  unfold actualVectorMixedEntryLogRate actualChiralSlopeRate
  split_ifs <;>ring

theorem actual_vector_Weyl_mixed_rate_symm(x w v acc:Fin N→ℂ):
    actualVectorWeylMixedLogRate x w v acc=actualVectorWeylMixedLogRate x v w acc:=by
  unfold actualVectorWeylMixedLogRate
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact actual_vector_mixed_entry_rate_symm x w v acc i j

theorem actual_vector_entry_log_rate_mixed_path_derivative {xt vt:ℂ→Fin N→ℂ}
    (X0:xt 0=x)(V0:vt 0=v)(nx:∀i,x i≠0)(I:Function.Injective x)
    (D:∀i:Fin N,HasDerivAt (fun t=>xt t i) (x i*w i) 0)
    (A:∀i:Fin N,HasDerivAt (fun t=>vt t i) (acc i) 0)(i j:Fin N):
    HasDerivAt (fun t=>actualVectorEntryLogRate (xt t) (vt t) i j) (actualVectorMixedEntryLogRate x w v acc i j) 0:=by
  by_cases E:j=i
  · simpa only [actualVectorEntryLogRate,actualVectorMixedEntryLogRate,if_pos E] using (hasDerivAt_const (0:ℂ) (0:ℂ))
  · have R:1-x j/x i≠0:=by
      intro H
      exact E (I ((div_eq_one_iff_eq (nx i)).mp (sub_eq_zero.mp H).symm))
    have Q:HasDerivAt (fun t=>xt t j/xt t i) ((x j/x i)*(w j-w i)) 0:=by
      have F:=(D j).fun_div (D i) (by rw [X0];exact nx i)
      rw [X0] at F
      apply F.congr_deriv
      field_simp [nx i] <;>ring
    have L:=(actual_chiral_slope_path_derivative (by rw [X0]) R Q).neg.mul ((A j).sub (A i))
    simp only [actualVectorEntryLogRate,actualVectorMixedEntryLogRate,if_neg E]
    apply L.congr_deriv
    simp only [Pi.neg_apply,Pi.sub_apply,X0,V0]
    ring

theorem actual_vector_Weyl_log_rate_mixed_path_derivative {xt vt:ℂ→Fin N→ℂ}
    (X0:xt 0=x)(V0:vt 0=v)(nx:∀i,x i≠0)(I:Function.Injective x)
    (D:∀i:Fin N,HasDerivAt (fun t=>xt t i) (x i*w i) 0)
    (A:∀i:Fin N,HasDerivAt (fun t=>vt t i) (acc i) 0):
    HasDerivAt (fun t=>actualVectorWeylLogRate (xt t) (vt t)) (actualVectorWeylMixedLogRate x w v acc) 0:=by
  unfold actualVectorWeylLogRate actualVectorWeylMixedLogRate
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact actual_vector_entry_log_rate_mixed_path_derivative X0 V0 nx I D A i j

#print axioms actual_vector_Weyl_mixed_rate_symm
#print axioms actual_vector_Weyl_log_rate_mixed_path_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
