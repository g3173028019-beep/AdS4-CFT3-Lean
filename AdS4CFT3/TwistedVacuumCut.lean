import AdS4CFT3.TwistedVacuumOrder
/-! # Exact positive cut flux for arbitrary rank
At the true selected vacuum the cumulative angular density of any prefix
equals a double sum of strictly positive crossing phase deficits, without
any continuum or asymptotic approximation. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset
def phaseDebt {N:ℕ}(w:Point N)(i j:Fin N):ℝ:=
  Real.pi-B (rpart w i-rpart w j) (apart w i+apart w j)
theorem phaseDebt_pos {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):0<phaseDebt w i j:=
  sub_pos.mpr (B_bound (halfangles S i j) _).2
theorem phaseDebt_tail {N:ℕ}{w:Point N}(S:State 1 w){ε:ℝ}(h:0<ε):∃D:ℝ,0≤D ∧
    ∀i j,rpart w i-rpart w j≥D→phaseDebt w i j≤ε:=by
  obtain ⟨D,Dp,H⟩:=uniform_phase_tail h;refine ⟨D,Dp,?_⟩;intro i j r;unfold phaseDebt;linarith [H _ r _ (halfangles S i j)]
private theorem frow {N:ℕ}{w:Point N}(S:State 1 w)(i:Fin N):apart w i+(∑j,edge w i j)=0:=by
  unfold edge;rw [sum_add_distrib,←mul_sum,total_sign,mul_comm Real.pi];simpa only [one_mul] using imag_eq S i
private theorem fanti {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):edge w i j= -edge w j i:=by
  unfold edge signI;rw [add_comm (apart w j) (apart w i),←neg_sub (rpart w i) (rpart w j),B_odd (halfangles S i j)];ring
theorem cut_flux {N:ℕ}{w:Point N}(S:State 1 w)(P:Finset (Fin N))(lower:∀i∈P,∀j∉P,i<j):
    (∑i∈P,apart w i)=∑i∈P,∑j∈univ\P,phaseDebt w i j:=by
  let Q:=univ\P
  have split(i): (∑j,edge w i j)=(∑j∈P,edge w i j)+(∑j∈Q,edge w i j):=by
    dsimp only [Q];rw [add_comm,Finset.sum_sdiff (subset_univ P)]
  have e:(∑i∈P,∑j∈P,edge w i j)= -(∑i∈P,∑j∈P,edge w i j):=by
    calc
      _=∑i∈P,∑j∈P,-edge w j i:=sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>fanti S i j))
      _=_:=by simp only [sum_neg_distrib];rw [Finset.sum_comm]
  have cancel:(∑i∈P,∑j∈P,edge w i j)=0:=by linarith
  have F:=Finset.sum_eq_zero (s:=P) (fun i _=>frow S i)
  simp_rw [split] at F;simp only [sum_add_distrib,cancel,zero_add] at F
  have eq:(∑i∈P,∑j∈Q,edge w i j)= -(∑i∈P,∑j∈Q,phaseDebt w i j):=by
    simp only [←sum_neg_distrib];apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
    have ij:=lower i hi j (mem_sdiff.mp hj).2
    unfold edge signI phaseDebt;simp only [if_pos ij,if_neg ij.asymm];ring
  change _=∑i∈P,∑j∈Q,_;linarith
theorem sum_angles_zero {N:ℕ}{w:Point N}(S:State 1 w):(∑i,apart w i)=0:=by
  have H:=cut_flux S univ (fun i _ j e=>False.elim (e (mem_univ j)));simpa using H
theorem strict_prefix {N:ℕ}{w:Point N}(S:State 1 w)(P:Finset (Fin N))(lower:∀i∈P,∀j∉P,i<j)
    (p:P.Nonempty)(q:(univ\P).Nonempty):0<(∑i∈P,apart w i) ∧ (∑i∈P,apart w i)<P.card*(Real.pi/4):=by
  constructor
  · rw [cut_flux S P lower];exact sum_pos (fun i _=>sum_pos (fun j _=>phaseDebt_pos S i j) q) p
  · have e:=sum_lt_sum_of_nonempty p (fun i _=>(angles S i).2);simpa only [sum_const,nsmul_eq_mul] using e
#print axioms cut_flux
#print axioms strict_prefix
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

